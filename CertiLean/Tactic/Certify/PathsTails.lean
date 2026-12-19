/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosureTailsHeader
import CertiLean.Tactic.Certify.CountedModule
import CertiLean.Tactic.Certify.PathsCases

/-!
# Callees with self tail calls on the closure cases

The closure cases `ClosureCasesReadyOn … true …` allow self tail calls (`selfTail`). This module
certifies a body of the line route at the inline-closure header whose paths are releases,
increments, field projections, closure applications, unboxings, scalar literals, `cases` blocks
and returns, each path ending in a return or a self call in tail position, and whose `cases`
blocks on objects are on the parameters that its self calls pass a field of back (the spines):

* `tailsLets`: the `let` declarations of every path of a body;
* `tailsSpines`: the spines of such a body, each parameter `x` with the positions `i` of the
  projections `let r := proj[i] x` that a self call passes at the position of `x`, and each such
  `r` with the same positions;
* `tailsRoom`: the largest sum of the increments of a path;
* `tailsReady`: the proof of `ClosureCasesReadyOn` of the body, one constructor per step;
* `certifyTails`: the theorems `f.certified.body_ready` and `f.certified.refines`, by
  `Closing.Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo`, under the premises
  `ApplicationsKeepReady`, `ApplicationsKeepUnreached` and `ApplicationsKeepFrameShapes` of the
  closure applications and the named premise `Closing.SelfTailCallsFrom` at the room of the body;
* `tails?`: `certifyTails` with the environment restored when it throws;
* `takesTails`: whether the route may take a body, which `Verdict` evaluates at the inline-closure
  header for it.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The bodies after the head `head` (a kernel head normal form) of a body: the body after a
`let`, an increment or a release, and the bodies of the alternatives of a `cases` block. -/
def tailsNext (head : Expr) : MetaM (Array Expr) := do
  match head.getAppFnArgs with
  | (``Code.let, #[_, _, next]) | (``Code.inc, #[_, _, _, _, _, next, _])
  | (``Code.dec, #[_, _, _, _, _, _, next, _]) => return #[next]
  | (``Code.cases, #[_, cases]) =>
    let #[_, _, _, _, alternativesArray] := (← Body.kernelWhnf cases).getAppArgs | return #[]
    (← Body.listElements (← mkAppM ``Array.toList #[alternativesArray])).mapM fun alternative =>
      mkAppM ``Alt.getCode #[alternative]
  | _ => return #[]

/-- The `let` declarations of every path of the body `code`, in order, and the largest sum of the
counts of the increments `inc x n c false` of a path. Track the smallest number
of increments spent before an application so we only require count preservation
when a closure call has room left to preserve. -/
partial def tailsBudget (code : Expr) (spent : Nat) : MetaM (Array Expr × Nat × Option Nat) := do
  let head ← Body.kernelWhnf code
  let declarations := match head.getAppFnArgs with
    | (``Code.let, #[_, declaration, _]) => #[declaration]
    | _ => #[]
  let count ← match head.getAppFnArgs with
    | (``Code.inc, #[_, _, count, _, _, _, _]) => do
      let .lit (.natVal value) ← Body.kernelWhnf count
        | throwError "tails: an increment by a count that is not a literal"
      pure value
    | _ => pure 0
  let mut first := none
  for declaration in declarations do
    let value := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration
    if (← Body.kernelWhnf value).isAppOf ``LetValue.fvar then first := some spent
  let mut found := declarations
  let mut room := 0
  for next in ← tailsNext head do
    let (lets, nextRoom, nextFirst) ← tailsBudget next (spent + count)
    if let some used := nextFirst then first := some (min used (first.getD used))
    found := found ++ lets
    room := max room nextRoom
  return (found, count + room, first)

/-- The declarations and maximum increment budget over all branches. -/
def tailsLets (code : Expr) : MetaM (Array Expr × Nat) := do
  let (lets, room, _) ← tailsBudget code 0
  return (lets, room)

/-- The name of the local `fvarId`. -/
def tailsName (fvarId : Expr) : MetaM Name := do
  let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)
    | throwError "tails: the local {fvarId} has no name"
  return name

/-- The spines of the body `code` of the declaration `self` with the parameters `params`: each
parameter `x` with the positions `i` (sorted) of the projections `let r := proj[i] x` (among
`lets`, the declarations of its paths) whose local `r` a self call passes at the position of `x`,
then each such local `r` with the positions of `x`. -/
def tailsSpines (self : Name) (params lets : Array Expr) : MetaM Expr := do
  let impure := mkConst ``Purity.impure
  let mut projected : Array (Name × Expr × Nat) := #[]
  let mut calls : Array Expr := #[]
  for declaration in lets do
    let value ← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.value) impure declaration)
    let fvarId := mkApp2 (mkConst ``LetDecl.fvarId) impure declaration
    match value.getAppFnArgs with
    | (``LetValue.oproj, #[_, index, objectId, _]) =>
      let .lit (.natVal position) ← Body.kernelWhnf index
        | throwError "tails: the position {index} of a projection is not a literal"
      projected := projected.push (← tailsName fvarId, objectId, position)
    | (``LetValue.fap, #[_, function, arguments, _]) =>
      if (← Body.decodeName function) == some self then calls := calls.push arguments
    | _ => pure ()
  let mut roots : Array (Name × Expr × Array Nat) := #[]
  let mut passed : Array (Expr × Name × Name) := #[]
  for arguments in calls do
    let values ← Body.listElements (← mkAppM ``Array.toList #[arguments])
    for (param, argument) in params.zip values do
      let (``Arg.fvar, #[_, local_]) := (← Body.kernelWhnf argument).getAppFnArgs | continue
      let paramName ← tailsName (← mkAppM ``Param.fvarId #[param])
      let localName ← tailsName local_
      let some (_, objectId, position) := projected.find? (·.1 == localName) | continue
      unless (← tailsName objectId) == paramName do continue
      roots := match roots.findIdx? (·.1 == paramName) with
        | some slot => roots.modify slot fun (name, root, positions) =>
          (name, root, if positions.contains position then positions else positions.push position)
        | none => roots.push (paramName, objectId, #[position])
      unless passed.any (·.2.1 == localName) do passed := passed.push (local_, localName, paramName)
  let entry (fvarId : Expr) (positions : Array Nat) : MetaM Expr := do
    mkAppM ``Prod.mk #[fvarId,
      ← mkListLit (mkConst ``Nat) ((positions.qsort (· < ·)).toList.map mkNatLit)]
  let mut entries := #[]
  for (_, root, positions) in roots do entries := entries.push (← entry root positions)
  for (local_, _, paramName) in passed do
    if let some (_, _, positions) := roots.find? (·.1 == paramName) then
      entries := entries.push (← entry local_ positions)
  if entries.isEmpty then throwError "tails: no self call passes a field of a parameter back"
  mkListLit (← mkAppM ``Prod #[mkConst ``FVarId, ← mkAppM ``List #[mkConst ``Nat]]) entries.toList

/-- A `cases` block `block` of `ClosureCasesReadyOn` at its parameters, indices and block with its
`count` premises: the equations before the last two by `Eq.refl`, the join points of the arms by
`Eq.refl` and the proofs `armProofs` of the arms. -/
def tailsCasesReady (block : Expr) (count : Nat) (armProofs : List (Expr × Expr)) :
    TermElabM Expr := do
  let premiseTypes ← forallBoundedTelescope (← inferType block) (some count)
    fun premises _ => premises.mapM fun premise => Meta.inferType premise
  let (some armsType, some joinsType) := (premiseTypes.back?, premiseTypes[count - 2]?)
    | throwError "tails: unexpected statement of {block}"
  let alternativeType := joinsType.bindingDomain!
  let joins ← Module.memPredicate joinsType
  let joinsProofs ← armProofs.mapM fun (alternative, _) => do
    return (alternative, ← reflOfEquation (mkApp joins alternative).headBeta)
  return mkAppN block
    ((← (premiseTypes.extract 0 (count - 2)).mapM fun type => reflOfEquation type) ++
      #[← Module.forallMem alternativeType joins joinsProofs,
        ← Module.forallMem alternativeType (← Module.memPredicate armsType) armProofs])

/-- The data of `tailsReady`: the parameters of `ClosureCasesReadyOn` and its default last index,
the declaration's name, the program, the certificate of the header, its build, the spines, the
object-tag layer and the premises `ApplicationsKeepReady`, `ApplicationsKeepUnreached` and
`ApplicationsKeepFrameShapes` of the closure applications. -/
structure TailsSetup where
  parameters : Array Expr
  self : Name
  program : Expr
  certificate : Expr
  built : Expr
  spines : Expr
  layer : Expr
  keeps : Expr
  keepsUnreached : Expr
  keepsShapes : Expr

/-- The proof of `ClosureCasesReadyOn … true …` of the body `code` from the owned locals `owned`
and the borrowed locals `borrowed` at the room `room`, no tagged and no shared local:

* a release `dec x 1 c false o` is `decrementOwned` (no object count) or `decrementOwnedKnown`,
  its local owned by `memberProof`;
* an increment by `n` is `increment`, its local owned or borrowed (`sourceProof`), at the room
  less `n`;
* a field projection is `projection` (its local borrowed after it), as in `pathsReady`;
* a closure application of `closure` to locals is `apply` at the application header of the
  inline-closure header (`applyHeader`), the closure and the arguments taken out of the owned
  locals (`ownedErase`), under the premises of the setup at the room `0` (`applyKeeps`);
* an unboxing is `unbox` (`scalarUnbox?`), a scalar literal `literal`;
* a self call in tail position is `selfTail` at `SelfTailSite.ofCheck`, the header of `lean_box`
  of the inline-closure header and the checks `spinesPassed` and `movedArguments` by the kernel;
* a `cases` block on a local of the spines is `objectCasesSpine`, any other `scalarIf` (on the C
  `if` route);
* a return is `ret`. -/
partial def tailsReady (setup : TailsSetup) (owned borrowed : Expr) (room : Nat) (code : Expr) :
    TermElabM Expr := do
  let parameters := setup.parameters
  let nilE ← mkListLit (mkConst ``FVarId) []
  let roomE := mkNatLit room
  let lists := #[owned, borrowed, roomE, nilE, nilE]
  let impure := mkConst ``Purity.impure
  let includes ← closureDataIncludes (← Term.exprToSyntax setup.program) true
  let builtS ← Term.exprToSyntax setup.built
  let given (value : Expr) : Expr → MetaM Expr := fun _ => pure value
  let untagged : Expr → MetaM Expr := fun type => do
    Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) []
  let head ← Body.kernelWhnf code
  if let some (.decrement objectId check objects next, _) ← releaseStep? head then
    let some member ← memberProof objectId owned
      | throwError "tails: the released local {objectId} is not owned"
    let nextReady ← tailsReady setup (← mkAppM ``List.erase #[owned, objectId]) nilE room next
    let terms := #[← `(⟨fun step => step, fun step => step⟩),
      ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
      ← `(($includes).refCount)]
    if let (``Option.some, #[_, known]) := (← Body.kernelWhnf objects).getAppFnArgs then
      return ← letReady ``ClosureCasesReadyOn.decrementOwnedKnown parameters
        (lists ++ #[objectId, check, ← Body.kernelWhnf known, next]) terms
        #[mkDecideProof, given member, untagged, reflOfEquation] nextReady
    return ← letReady ``ClosureCasesReadyOn.decrementOwned parameters
      (lists ++ #[objectId, check, next]) terms #[given member, untagged, reflOfEquation] nextReady
  match head.getAppFnArgs with
  | (``Code.inc, #[_, objectId, count, check, persistent, next, _]) =>
    let .lit (.natVal value) ← Body.kernelWhnf count
      | throwError "tails: an increment by a count that is not a literal"
    unless value ≤ room && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do
      throwError "tails: an increment by {value} at room {room}"
    let nextReady ← tailsReady setup
      (← mkAppM ``HAppend.hAppend #[← mkAppM ``List.replicate #[count, objectId], owned])
      borrowed (room - value) next
    letReady ``ClosureCasesReadyOn.increment parameters
      #[owned, borrowed, mkNatLit (room - value), nilE, nilE, objectId, count, check, next]
      #[← `(($includes).refCount),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $builtS))]
      #[mkDecideProof, sourceProof objectId owned borrowed] nextReady
  | (``Code.let, #[_, declaration, next]) =>
    let fvarId := mkApp2 (mkConst ``LetDecl.fvarId) impure declaration
    let value ← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.value) impure declaration)
    match value.getAppFnArgs with
    | (``LetValue.oproj, #[_, index, objectId, _]) =>
      let nextReady ← tailsReady setup owned (← mkAppM ``List.cons #[fvarId, borrowed]) room next
      letReady ``ClosureCasesReadyOn.projection parameters
        (lists ++ #[declaration, next, ← Body.kernelWhnf index, objectId])
        #[← `(rfl),
          ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
            $(← Term.exprToSyntax setup.certificate) [] $builtS)]
        #[reflOfEquation, reflOfEquation, reflOfEquation,
          fun type => sourceProof objectId owned borrowed type,
          mkDecideProof, mkDecideProof, mkDecideProof, mkDecideProof, reflOfEquation] nextReady
    | (``LetValue.fvar, #[_, closure, arguments]) =>
      let consumed ← argumentLocals arguments
      let (rest, perm) ← ownedErase owned (closure :: consumed)
      let (arityE, header, argumentTypes) ← applyHeader setup.built consumed.length
      let (keeps, rooms) ← applyKeeps setup.keeps room false
      let nextReady ← tailsReady setup (← mkAppM ``List.cons #[fvarId, rest]) nilE room next
      letReady ``ClosureCasesReadyOn.apply parameters
        (lists ++ #[declaration, next, closure, arguments, arityE,
          ← mkListLit (mkConst ``FVarId) consumed, rest]) #[]
        #[reflOfEquation, header, reflOfEquation, reflOfEquation, reflOfEquation, mkDecideProof,
          argumentTypes, reflOfEquation, given perm, mkDecideProof, mkDecideProof, mkDecideProof,
          mkDecideProof, reflOfEquation, given keeps, given setup.keepsUnreached,
          fun type => return .lam `_ type.bindingDomain! setup.keepsShapes .default, rooms]
        nextReady
    | (``LetValue.fap, #[_, function, _, _]) =>
      unless (← Body.decodeName function) == some setup.self do
        throwError "tails: a call of {function} that is no self call"
      -- `selfTail` has no body after it: the proof drops the last argument of `letReady`.
      let site (type : Expr) : MetaM Expr := do
        let #[directContext, _, _] := type.getAppArgs
          | throwError "tails: unexpected premise {type}"
        let checked ← kernelTrueEq "selfTailCheck" (← mkEq
          (mkApp3 (mkConst ``selfTailCheck) directContext declaration next) (mkConst ``Bool.true))
        return mkApp4 (mkConst ``SelfTailSite.ofCheck) directContext declaration next checked
      let header ← Term.elabTerm (← `(Classical.choice
        (CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build
          _ _ _ $builtS))) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let header ← instantiateMVars header
      return (← letReady ``ClosureCasesReadyOn.selfTail parameters (lists ++ #[declaration, next])
        #[] #[reflOfEquation, site, given header, kernelTrueEq "spinesPassed",
          kernelTrueEq "movedArguments"]
        (mkConst ``True.intro)).appFn!
    | (``LetValue.unbox, #[_, valueId, _]) =>
      let some scalar ← scalarUnbox?
          (← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.type) impure declaration))
        | throwError "tails: an unboxing to a type that is not a scalar"
      let #[type, surface, destinationClightType] := (← inferType scalar).getAppArgs
        | throwError "tails: unexpected proof {scalar} of ScalarUnbox"
      let nextReady ← tailsReady setup owned borrowed room next
      letReady ``ClosureCasesReadyOn.unbox parameters
        (lists ++ #[declaration, next, valueId, type, surface, destinationClightType])
        #[← `(rfl),
          ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
            $(← Term.exprToSyntax setup.certificate) [] $builtS),
          ← `(⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩)]
        #[given scalar, reflOfEquation, reflOfEquation, mkDecideProof, mkDecideProof,
          mkDecideProof, mkDecideProof, mkDecideProof] nextReady
    | (``LetValue.lit, #[_, literal]) =>
      let nextReady ← tailsReady setup owned borrowed room next
      letReady ``ClosureCasesReadyOn.literal parameters (lists ++ #[declaration, next, literal])
        #[← `(fun _ _ _ _ evaluation => evaluation)]
        #[reflOfEquation, given (mkApp2 (mkConst ``isScalarLiteral_sound) literal
            (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))),
          mkDecideProof, mkDecideProof, mkDecideProof, mkDecideProof, mkDecideProof] nextReady
    | _ => throwError "tails: a let of a value that the closure cases do not take"
  | (``Code.cases, #[_, cases]) =>
    let #[_, typeName, resultType, discriminant, alternativesArray] :=
        (← Body.kernelWhnf cases).getAppArgs
      | throwError "tails: unexpected cases block"
    let alternatives ← mkAppM ``Array.toList #[alternativesArray]
    let armProofs ← (← Body.listElements alternatives).toList.mapM fun alternative => do
      return (alternative,
        ← tailsReady setup owned borrowed room (← mkAppM ``Alt.getCode #[alternative]))
    let block := lists ++ #[discriminant]
    if let some (indices, member) ← spineMember discriminant setup.spines then
      let block := mkAppN (mkConst ``ClosureCasesReadyOn.objectCasesSpine)
        (parameters ++ block ++ #[indices, typeName, resultType, alternatives, member])
      let .forallE _ liveType _ _ ← whnf (← inferType block)
        | throwError "tails: unexpected statement of {block}"
      let live ← sourceProof discriminant owned borrowed liveType
      return ← tailsCasesReady (mkAppN block #[live, setup.layer]) 3 armProofs
    -- Select the constructor using the same branch test as the C emitter.
    -- Both routes verify the discriminant, the emitted branch and every arm.
    let switch ← Body.kernelTrue
      (mkApp (mkConst ``EmitC.SemanticBridge.caseAlternativesUseSwitch) alternatives)
    let ctor := if switch then ``ClosureCasesReadyOn.scalarSwitch else ``ClosureCasesReadyOn.scalarIf
    tailsCasesReady (mkAppN (mkConst ctor)
      (parameters ++ lists ++ #[typeName, resultType, discriminant, alternatives])) 4 armProofs
  | (``Code.return, #[_, fvarId]) =>
    return mkAppN (mkConst ``ClosureCasesReadyOn.ret) (parameters ++ lists ++ #[fvarId])
  | _ => throwError "tails: a body that the closure cases do not take"

/-- Whether some path of the impure body `code` of `self` applies a closure and whether some path
ends in a self call in tail position (`Closing.selfTailCall`), or `none` when a step of a path is
not one that `tailsReady` takes: releases and increments that are not persistent, closure
applications of arity 1 to 16, field projections, unboxings, literals, `cases` blocks and
returns. -/
partial def tailsShape (self : Name) : Code .impure → Option (Bool × Bool)
  | .let declaration next =>
    match declaration.value with
    | .fvar _ arguments =>
      if 0 < arguments.size && arguments.size ≤ EmitC.RuntimeHeaderClight.closureMaxArgs then
        (tailsShape self next).map fun (_, tail) => (true, tail)
      else none
    | .fap .. => if Closing.selfTailCall self declaration next then some (false, true) else none
    | .oproj .. | .unbox .. | .lit _ => tailsShape self next
    | _ => none
  | .inc _ _ _ persistent next _ | .dec _ _ _ persistent _ next _ =>
    if persistent then none else tailsShape self next
  | .cases cases => cases.alts.foldl (init := some (false, false)) fun shape alternative => do
    let (applies, tail) ← shape
    let (appliesHere, tailHere) ← tailsShape self alternative.getCode
    pure (applies || appliesHere, tail || tailHere)
  | .return _ => some (false, false)
  | _ => none

/-- Whether the route of `certifyTails` may take the impure body `code` of `self` at the
inline-closure header: its paths are of the steps that `tailsReady` takes (`tailsShape`), some
path applies a closure and some path ends in a self call in tail position. -/
def takesTails (self : Name) (code : Code .impure) : Bool :=
  tailsShape self code == some (true, true)

/-- The premises of the claim of `certifyTails`, as the report states them. -/
def tailsPremise (room : Nat) : String :=
  s!"{premise}; the closure applications keep the caller's locals ready (ApplicationsKeepReady), \
    the values that they do not reach (ApplicationsKeepUnreached) and the payloads that the \
    caller's frame reaches (ApplicationsKeepFrameShapes); every run of the body makes its calls \
    from heaps whose counts have room for {room} increment(s) (Closing.SelfTailCallsFrom at \
    Closing.HeapCountsFit {room})"

/-- The route for a body of the line route at the inline-closure header with self calls in tail
position (see the module documentation): it adds `f.certified.inline_closure`, the theorem
`f.certified.body_ready`, `ClosureCasesReadyOn … true …` of the body over the generated callee of its
declaration for every call relation `call` under the premises `ApplicationsKeepReady`,
`ApplicationsKeepUnreached` and `ApplicationsKeepFrameShapes` of `MatchedApplyClosure call`
(`tailsReady`, on the parameters of object type that are not borrowed, at the spines `tailsSpines`
and the room `tailsRoom`), and `f.certified.refines`, the claim of
`headerEntryClosureTailsRefinesTo` at the reached memories (`initialClaim`), with the premises
`pointers` and `restrict` (`Closing.SelfTailCallsFrom`) of that theorem. It throws when a step of
the body is not one that `tailsReady` takes. -/
def certifyTails (hooks : Module.Hooks) (context : Context) : TermElabM Outcome := do
  unless context.header && context.line && context.papTargetsE?.isNone do
    throwError "tails: {context.f} is not of the line route at the inline-closure header"
  let ns := context.refinesName.getPrefix
  let params ← Body.listElements (← mkAppM ``Array.toList
    #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[context.paramsE]]])
  let (lets, room, first) ← tailsBudget context.codeE 0
  let counts := first.any (· < room)
  let countScope := if counts then " Closure applications must preserve counts (ApplicationsKeepCounts)." else ""
  let scope := tailsPremise room ++ countScope
  let spinesE ← tailsSpines context.f params lets
  -- The owned parameters: those of object type that are not borrowed.
  let mut keptNames := #[]
  for param in params do
    if (← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
          (← mkAppM ``Param.type #[param]))) &&
        !(← Body.kernelTrue (← mkAppM ``Param.borrow #[param])) then
      keptNames := keptNames.push (← tailsName (← mkAppM ``Param.fvarId #[param]))
  let paramType := mkApp (mkConst ``Param) (mkConst ``Purity.impure)
  let keepE ← withLocalDeclD `param paramType fun param => do
    mkLambdaFVars #[param] (← mkAppM ``List.elem
      #[← mkAppM ``FVarId.name #[← mkAppM ``Param.fvarId #[param]],
        ← mkListLit (mkConst ``Name) (keptNames.toList.map toExpr)])
  let (inlineName, inlineHeartbeats) ← addInlineClosure hooks context
  let inlineE := mkConst inlineName
  let built := mkApp2 (mkConst ``Closing.Input.inlineHeader_build_eq) context.inputE inlineE
  let readyE := mkConst context.readyName
  let globalsE := mkApp (mkConst ``GlobalInfo.ofDecls) (← mkListLit (← inferType context.paramsE)
    [context.paramsE])
  let claim := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.headerEntryClosureTailsRefinesTo)
    #[context.inputE, mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
        context.inputE readyE,
      mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) context.inputE readyE, inlineE,
      globalsE, keepE, spinesE, mkNatLit room, ← mkListLit (mkConst ``Name) [], mkConst ``Bool.true]
  let noFunctions := mkLambda `_ .default (mkConst ``Name)
    (mkApp (mkConst ``Option.none [0]) (mkConst ``Clight.Function))
  forallBoundedTelescope (← inferType claim) (some 2) fun fixed statement => do
  let #[call, code] := fixed | throwError "tails: unexpected statement of {claim}"
  forallBoundedTelescope (← Meta.instantiateForall statement #[noFunctions]) (some 6)
      fun premises conclusion => do
  let #[callees, reads, results, pointers, restrict, bodyReadyPremise] := premises
    | throwError "tails: unexpected statement of {claim}"
  let applications := mkApp (mkConst ``MatchedApplyClosure) call
  withKeeps true counts call fun keeps? => do
  let some keeps := keeps? | throwError "tails: missing closure premises"
  withLocalDeclD `keepsUnreached (mkApp (mkConst ``ApplicationsKeepUnreached) applications)
      fun keepsUnreached =>
  withLocalDeclD `keepsShapes (mkApp (mkConst ``ApplicationsKeepFrameShapes) applications)
      fun keepsShapes => do
    let bodyReadyType ← instantiateMVars (← inferType bodyReadyPremise)
    let arguments := bodyReadyType.getAppArgs
    unless bodyReadyType.isAppOfArity ``ClosureCasesReadyOn 28 do
      throwError "tails: unexpected statement of {claim}"
    let (certificate, program, runtime) := (arguments[7]!, arguments[8]!, arguments[9]!)
    let proof ← tailsReady
      { parameters := arguments.extract 0 21 |>.push arguments[27]!, self := context.f, program,
        certificate, built, spines := spinesE,
        layer := ← objectTagLayer program runtime certificate built, keeps, keepsUnreached,
        keepsShapes }
      arguments[21]! arguments[22]! room context.codeE
    let binders := #[call, keeps, keepsUnreached, keepsShapes]
    let bodyHeartbeats ← hooks.addTheorem context.bodyReadyName
      (← mkForallFVars binders bodyReadyType) (← mkLambdaFVars binders proof)
      s!"The body `{ns ++ `code}` of `{context.f}`, whose paths end in returns or self calls in \
        tail position, is certified by `ClosureCasesReadyOn … true …` over the generated callee of \
        its declaration on the line route at the inline-closure header, for every call relation \
        `call`, under the premises `ApplicationsKeepReady`, `ApplicationsKeepUnreached` and \
        `ApplicationsKeepFrameShapes` of `MatchedApplyClosure call`: one constructor per step, \
        `selfTail` per self call, at the room {room} of its increments.{countScope}"
    let (conclusion, initial) := initialClaim true context.inputE (some (inlineName, ()))
      conclusion
    let outer := #[call, code, callees, reads, results, keeps, keepsUnreached, keepsShapes,
      pointers, restrict]
    let proof := initial (mkAppN claim (#[call, code, noFunctions, callees, reads, results,
      pointers, restrict, mkAppN (mkConst context.bodyReadyName) binders]))
    let refinesHeartbeats ← hooks.addTheorem context.refinesName
      (← mkForallFVars outer conclusion) (← mkLambdaFVars outer proof)
      s!"The Clight function of the input `{ns ++ `input}` refines the impure LCNF body of the \
        declaration of `{context.f}`, whose paths end in returns or self calls in tail position, \
        from every caller whose memory has the counts and the closure blocks of the source heap \
        (`headerEntryClosureTailsRefinesTo`, claim level 1 with the premises {scope})."
    return { increments := room, premise := scope,
             theorems := #[(inlineName, inlineHeartbeats), (context.bodyReadyName, bodyHeartbeats),
               (context.refinesName, refinesHeartbeats)] }

/-- When `run`, `certifyTails`, or `none` with the environment restored when it throws; `none`
otherwise. -/
def tails? (hooks : Module.Hooks) (context : Context) (run : Bool) :
    TermElabM (Option Outcome) := do
  unless run do return none
  let env ← getEnv
  try some <$> certifyTails hooks context
  catch _ => setEnv env; pure none

end CertiLean.Tactic.Certify.Counted
