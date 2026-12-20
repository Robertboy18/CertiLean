/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.ClosureNoCalls
import CertiLean.Tactic.Certify.CountedModule
import CertiLean.Tactic.Certify.PathsCases
import CertiLean.Tactic.Certify.RestartClaim

/-!
# Callees with self tail calls on the closure cases

The closure cases `ClosureCasesReadyOn … true …` allow self tail calls (`selfTail`). This module
certifies a body of the line route at the inline-closure header whose paths are releases,
increments, field projections, closure applications, unboxings, scalar literals, `cases` blocks
and returns, each path ending in a return or a self call in tail position, and whose `cases`
blocks on objects inspect either a recursive spine or the result of a closure
application under the additional premise `ApplicationsReturnConstructors`:

The same rules check nonrecursive helpers that branch on their parameters.
For these helpers `SelfTailCallsFrom.of_noCalls` discharges the restart premise.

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
then each such local `r` with the positions of `x`. Also collect the parameters
passed unchanged to a recursive call. They need a reference in the entry frame
even if the compiler borrows them, since the restart moves each argument. -/
def tailsInputs (self : Name) (params lets : Array Expr) : MetaM (Expr × NameSet) := do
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
  let mut forwarded : NameSet := {}
  let mut roots : Array (Name × Expr × Array Nat) := #[]
  let mut passed : Array (Expr × Name × Name) := #[]
  for arguments in calls do
    let values ← Body.listElements (← mkAppM ``Array.toList #[arguments])
    for (param, argument) in params.zip values do
      let (``Arg.fvar, #[_, local_]) := (← Body.kernelWhnf argument).getAppFnArgs | continue
      let paramName ← tailsName (← mkAppM ``Param.fvarId #[param])
      let localName ← tailsName local_
      if localName == paramName then forwarded := forwarded.insert localName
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
  let type ← mkAppM ``Prod #[mkConst ``FVarId, ← mkAppM ``List #[mkConst ``Nat]]
  return (← mkListLit type entries.toList, forwarded)

/-- In a nonrecursive case analysis no field has to survive a restart.
Require a constructor tag only for the object parameters inspected directly
by the body. An empty list of positions places no condition on their fields. -/
private def parameterSpines (params : Array Expr) (code : Expr) : MetaM Expr := do
  let (discriminants, _) ← blockDiscriminants code
  let mut entries := #[]
  for param in params do
    let id ← mkAppM ``Param.fvarId #[param]
    if discriminants.contains (← tailsName id) &&
        (← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
          (← mkAppM ``Param.type #[param]))) then
      entries := entries.push (← mkAppM ``Prod.mk #[id, ← mkListLit (mkConst ``Nat) []])
  let some entry := entries[0]? | throwError "tails: no case on an object parameter"
  mkListLit (← inferType entry) entries.toList

/-- Projection spines without the additional information about forwarded arguments. -/
def tailsSpines (self : Name) (params lets : Array Expr) : MetaM Expr :=
  return (← tailsInputs self params lets).1

/-- A `cases` block `block` of `ClosureCasesReadyOn` at its parameters, indices and block with its
`count` premises: the equations before the last two by `Eq.refl`, the join points of the arms by
`Eq.refl` and the proofs `armProofs` of the arms. -/
def tailsCasesReady (block : Expr) (count : Nat) (armProofs : List (Expr × Expr)) :
    TermElabM Expr := do
  let premiseTypes ← forallBoundedTelescope (← inferType block) (some count)
    fun premises _ => premises.mapM fun premise => Meta.inferType premise
  let (some armsType, some joinsType) := (premiseTypes.back?, premiseTypes[count - 2]?)
    | throwError "tails: unexpected statement of {block}"
  -- A closure may return an object. Its tag needs a separate proof before
  -- the cases block can use a scalar branch rule.
  if block.isAppOf ``ClosureCasesReadyOn.scalarIf || block.isAppOf ``ClosureCasesReadyOn.scalarSwitch then
    let some (_, actual, byte) := premiseTypes[0]!.eq?
      | throwError "tails: missing branch type"
    unless ← isDefEq (← Body.kernelWhnf actual) byte do
      throwError "tails: branching on a closure result requires a UInt8 or a proved object tag"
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
  /-- Used only when an arm inspects a closure result directly. -/
  returnsConstructors : Expr

/-- Roots still owned at the next closure call. Intervening releases and the call's
consumed arguments leave the frame. Each choice is checked again by the prefix proof. -/
private partial def borrowRoots (owned code : Expr) : MetaM (Option Expr) := do
  let head ← Body.kernelWhnf code
  if let some (.decrement x _ _ next, _) ← releaseStep? head then
    return ← borrowRoots (← mkAppM ``List.erase #[owned, x]) next
  match head.getAppFnArgs with
  | (``Code.inc, #[_, x, n, _, _, next, _]) =>
    borrowRoots (← mkAppM ``HAppend.hAppend #[← mkAppM ``List.replicate #[n, x], owned]) next
  | (``Code.let, #[_, decl, next]) =>
    let v ← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) decl)
    match v.getAppFnArgs with
    | (``LetValue.oproj, _) => borrowRoots owned next
    | (``LetValue.fvar, #[_, closure, args]) =>
      return some (← ownedErase owned (closure :: (← argumentLocals args (skipErased := true)))).1
    | _ => return none
  | _ => return none

/-- Delay building the path until its final owned list and code are known. -/
private structure BorrowPath where
  roots : Expr
  start : Array Expr
  links : Expr
  locals : Expr
  build : Array Expr → Expr → TermElabM Expr

/-- Track only projections rooted in the surviving frame. The kernel checks each link
when it is introduced, and every root again at each release and application. -/
private partial def tailsPath (setup : TailsSetup) (owned borrowed : Expr) (room : Nat) (code : Expr)
    (loans : Option BorrowPath := none) : TermElabM Expr := do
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
  let advance (ordinary tracked : Name) (args : Array Expr) (terms : Array Term)
      (closing : Array (Expr → MetaM Expr)) (nextOwned nextBorrowed : Expr)
      (nextRoom : Nat) (next : Expr) (active : Option BorrowPath := loans)
      (add : Option (Expr × Expr) := none) : TermElabM Expr := do
    let roomIndex := mkNatLit (if tracked == ``BorrowPrefix.increment then nextRoom else room)
    let some path := active | do
      let tail ← tailsPath setup nextOwned nextBorrowed nextRoom next
      return ← letReady ordinary parameters
        (#[owned, borrowed, roomIndex, nilE, nilE] ++ args) terms closing tail
    let mut links := path.links
    let mut locals := path.locals
    if let some (child, parent) := add then
      links ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[child, parent], links]
      locals ← mkAppM ``List.cons #[child, locals]
    let projection := tracked == ``BorrowPrefix.projection
    let call := tracked == ``BorrowPrefix.applyErased
    let drop := tracked == ``BorrowPrefix.decrementOwned || tracked == ``BorrowPrefix.decrementOwnedKnown
    let inputs := #[owned, borrowed, roomIndex, path.links] ++
      (if projection then #[links] else #[]) ++ args
    let checkLinks (type : Expr) : MetaM Expr := do
      let pred ← Module.memPredicate type
      let entries := (← Body.listElements links).toList
      let previous := if add.isSome then entries.drop 1 else entries
      let mem (x xs : Expr) : MetaM Expr := do
        let some h ← memberProof x xs | throwError "tails: a borrow escaped its owning frame"
        return h
      let both (a b : Expr) : MetaM Expr := mkAppM ``And.intro #[a, b]
      Module.forallMem type.bindingDomain! pred (← entries.zipIdx.mapM fun (pair, i) => do
        let #[_, _, child, root] := pair.getAppArgs | throwError "tails: expected a borrow link"
        let #[left, right] := ((mkApp pred pair).headBeta).getAppArgs
          | throwError "tails: expected a link condition"
        if projection then
          let #[newLink, oldLink] := right.getAppArgs | throwError "tails: expected a projection"
          let fresh ← mkDecideProof left
          if add.isSome && i == 0 then
            return (pair, ← both fresh (mkApp3 (mkConst ``Or.inl) newLink oldLink
              (← mkEqRefl pair)))
          let h ← Module.memAt type.bindingDomain! previous (if add.isSome then i - 1 else i)
          let keep ← both h (← mkDecideProof oldLink.appArg!)
          return (pair, ← both fresh (mkApp3 (mkConst ``Or.inr) newLink oldLink keep))
        let survives ← mem root (if call then args.back! else nextOwned)
        let valid ← if call then both survives (← mkDecideProof right.appArg!) else pure survives
        return (pair, ← both (← mem child borrowed) valid))
    let proofs := if projection || drop || call then closing.push checkLinks else closing
    let build := fun params tail => do
      path.build params (← letReady tracked params inputs terms proofs tail)
    unless call do
      return ← tailsPath setup nextOwned (if drop then locals else nextBorrowed) nextRoom next
        (some { path with links, locals, build })
    let tail ← tailsPath setup nextOwned locals nextRoom next
    let final := #[nextOwned, locals, mkNatLit nextRoom, next]
    let p := parameters
    let params := #[p[5]!, p[8]!, p[9]!, p[10]!, p[12]!, p[14]!, p[16]!, p[17]!, p[19]!,
      nilE, nilE] ++ final
    let empty ← mkListLit (← mkAppM ``Prod #[mkConst ``FVarId, mkConst ``FVarId]) []
    let proof ← build params (mkAppN (mkConst ``BorrowPrefix.done) (params.push empty))
    return mkAppN (mkConst ``ClosureCasesReadyOn.retain)
      (parameters ++ path.start ++ final ++ #[proof, tail])
  -- Each alternative starts with the same frame. The caller supplies the
  -- frame after consumption when the discriminant is a fresh call result.
  let arms (alts owners loans : Expr) := do
    (← Body.listElements alts).toList.mapM fun alt => do
      return (alt, ← tailsPath setup owners loans room (← mkAppM ``Alt.getCode #[alt]))
  let head ← Body.kernelWhnf code
  if let some (.decrement objectId check objects next, _) ← releaseStep? head then
    let some member ← memberProof objectId owned
      | throwError "tails: the released local {objectId} is not owned"
    let rest ← mkAppM ``List.erase #[owned, objectId]
    let terms := #[← `(⟨fun step => step, fun step => step⟩),
      ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
      ← `(($includes).refCount)]
    if let (``Option.some, #[_, known]) := (← Body.kernelWhnf objects).getAppFnArgs then
      return ← advance ``ClosureCasesReadyOn.decrementOwnedKnown ``BorrowPrefix.decrementOwnedKnown
        #[objectId, check, ← Body.kernelWhnf known, next] terms
        #[mkDecideProof, given member, untagged, reflOfEquation] rest nilE room next
    return ← advance ``ClosureCasesReadyOn.decrementOwned ``BorrowPrefix.decrementOwned
      #[objectId, check, next] terms #[given member, untagged, reflOfEquation] rest nilE room next
  match head.getAppFnArgs with
  | (``Code.inc, #[_, objectId, count, check, persistent, next, _]) =>
    let .lit (.natVal value) ← Body.kernelWhnf count
      | throwError "tails: an increment by a count that is not a literal"
    unless value ≤ room && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do
      throwError "tails: an increment by {value} at room {room}"
    let more ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.replicate #[count, objectId], owned]
    advance ``ClosureCasesReadyOn.increment ``BorrowPrefix.increment #[objectId, count, check, next]
      #[← `(($includes).refCount),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $builtS))]
      #[mkDecideProof, sourceProof objectId owned borrowed] more borrowed (room - value) next
  | (``Code.let, #[_, declaration, next]) =>
    let fvarId := mkApp2 (mkConst ``LetDecl.fvarId) impure declaration
    let value ← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.value) impure declaration)
    match value.getAppFnArgs with
    | (``LetValue.oproj, #[_, index, objectId, _]) =>
      let roots ← match loans with
        | some path => pure (some path.roots)
        | none => borrowRoots owned next
      let mut active := loans
      let mut add := none
      if let some frame := roots then
        if (← memberProof objectId frame).isSome then
          add := some (fvarId, objectId)
          if active.isNone then
            let empty ← mkListLit (← mkAppM ``Prod #[mkConst ``FVarId, mkConst ``FVarId]) []
            active := some ⟨frame, lists.push code, empty, nilE, fun _ tail => pure tail⟩
      let borrowed' ← mkAppM ``List.cons #[fvarId, borrowed]
      advance ``ClosureCasesReadyOn.projection ``BorrowPrefix.projection
        #[declaration, next, ← Body.kernelWhnf index, objectId]
        #[← `(rfl),
          ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
            $(← Term.exprToSyntax setup.certificate) [] $builtS)]
        #[reflOfEquation, reflOfEquation, reflOfEquation,
          fun type => sourceProof objectId owned borrowed type,
          mkDecideProof, mkDecideProof, mkDecideProof, mkDecideProof, reflOfEquation]
        owned borrowed' room next active add
    | (``LetValue.fvar, #[_, closure, arguments]) =>
      -- Every argument occupies a slot in the header, but erased slots own no locals.
      let consumed ← argumentLocals arguments (skipErased := true)
      let size := (← Body.listElements (← mkAppM ``Array.toList #[arguments])).size
      let (rest, perm) ← ownedErase owned (closure :: consumed)
      let (arityE, header, argumentTypes) ← applyHeader setup.built size
      let (keeps, rooms) ← applyKeeps setup.keeps room false
      let args := #[closure, arguments, arityE, ← mkListLit (mkConst ``FVarId) consumed, rest]
      let inputs : Array (Expr → MetaM Expr) :=
        #[reflOfEquation, header, reflOfEquation, reflOfEquation, reflOfEquation, mkDecideProof,
          argumentTypes, erasedBoxProof setup.built]
      let frame : Array (Expr → MetaM Expr) :=
        #[reflOfEquation, given perm, mkDecideProof, mkDecideProof, mkDecideProof,
          mkDecideProof, reflOfEquation, given keeps, given setup.keepsUnreached,
          fun type => return .lam `_ type.bindingDomain! setup.keepsShapes .default, rooms]
      let owners ← mkAppM ``List.cons #[fvarId, rest]
      -- A matched application establishes the result tag, but does not
      -- carry borrowed fields into the arms. Preserve the ordinary rule
      -- for a branch on a different local or a tracked borrow.
      if loans.isNone then
        if let (``Code.cases, #[_, cases]) := (← Body.kernelWhnf next).getAppFnArgs then
          let #[_, name, result, discr, alts] := (← Body.kernelWhnf cases).getAppArgs
            | throwError "tails: unexpected cases block"
          if (← tailsName discr) == (← tailsName fvarId) then
            let alternatives ← mkAppM ``Array.toList #[alts]
            let block ← letReady ``ClosureCasesReadyOn.applyCases parameters
              (lists ++ #[declaration, name, result, alternatives] ++ args) #[]
              (inputs ++ frame ++ #[given setup.returnsConstructors])
              setup.layer
            return ← tailsCasesReady block 3 (← arms alternatives owners nilE)
      advance ``ClosureCasesReadyOn.applyErased ``BorrowPrefix.applyErased (#[declaration, next] ++ args)
        #[] (inputs ++ frame) owners nilE room next
    | (``LetValue.ctor, #[_, info, arguments, _]) =>
      let allowed := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let setter := #[← `(($includes).constructor),
        ← `(Classical.choice
          ((EmitC.GeneratedMain.InlineRuntimeHeaderClight.initializationBoundaryCertificate_of_build
            _ _ _ $builtS).elim fun ids initialization => ⟨{ ids, initialization }⟩))]
      let (``Code.return, #[_, result]) := (← Body.kernelWhnf next).getAppFnArgs
        | do
          -- Move the field owners into a single new owner for the constructor.
          let consumed ← argumentLocals arguments
          let (rest, perm) ← ownedErase owned consumed
          let tail ← tailsPath setup (← mkAppM ``List.cons #[fvarId, rest]) borrowed room next
          return ← letReady ``ClosureCasesReadyOn.constructorOwned parameters
            #[owned, borrowed, roomE, declaration, next, allowed, info, arguments,
              ← mkListLit (mkConst ``FVarId) consumed, rest] setter
            #[reflOfEquation, mkDecideProof, reflOfEquation, given perm, mkDecideProof,
              mkDecideProof, reflOfEquation, mkDecideProof] tail
      unless (← tailsName result) == (← tailsName fvarId) do
        throwError "tails: the return does not use the constructor result"
      let fields (proj : Name) := mkApp (mkConst proj) info
      let zero (proj : Name) := mkEq (fields proj) (mkNatLit 0)
      let scalar := mkAnd (← zero ``CtorInfo.size)
        (mkAnd (← zero ``CtorInfo.usize) (← zero ``CtorInfo.ssize))
      let args := lists ++ #[declaration, allowed]
      if ← Body.kernelTrue (← mkDecide scalar) then
        let shape := mkApp3 (mkConst ``EmitC.Clight1.BoxedScalarValue.constructor)
          info arguments (← mkDecideProof scalar)
        return (← letReady ``ClosureCasesReadyOn.returnScalar parameters
          (args.push (fields ``CtorInfo.cidx))
          #[← `(EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _ $builtS),
            ← `(fun _ _ _ _ evaluation => evaluation)]
          #[given shape, mkDecideProof, reflOfEquation] (mkConst ``True.intro)).appFn!
      return (← letReady ``ClosureCasesReadyOn.returnConstructor parameters
        (args ++ #[info, arguments])
        setter
        #[reflOfEquation, mkDecideProof] (mkConst ``True.intro)).appFn!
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
      let nextReady ← tailsPath setup owned borrowed room next
      letReady ``ClosureCasesReadyOn.unbox parameters
        (lists ++ #[declaration, next, valueId, type, surface, destinationClightType])
        #[← `(rfl),
          ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
            $(← Term.exprToSyntax setup.certificate) [] $builtS),
          ← `(⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩)]
        #[given scalar, reflOfEquation, reflOfEquation, mkDecideProof, mkDecideProof,
          mkDecideProof, mkDecideProof, mkDecideProof] nextReady
    | (``LetValue.lit, #[_, literal]) =>
      let nextReady ← tailsPath setup owned borrowed room next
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
    let armProofs ← arms alternatives owned borrowed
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

/-- The proof of `ClosureCasesReadyOn … true …` of the body `code` from the owned locals `owned`
and the borrowed locals `borrowed` at the room `room`, no tagged and no shared local:

* a release `dec x 1 c false o` is `decrementOwned` (no object count) or `decrementOwnedKnown`,
  its local owned by `memberProof`;
* an increment by `n` is `increment`, its local owned or borrowed (`sourceProof`), at the room
  less `n`;
* a field projection is `projection` (its local borrowed after it), as in `pathsReady`;
* a closure application of `closure` to locals is `apply` at the application header of the
  inline-closure header (`applyHeader`), the closure and the arguments taken out of the owned
  locals (`ownedErase`), under the premises of the setup with the remaining increment budget (`applyKeeps`);
* an unboxing is `unbox` (`scalarUnbox?`), a scalar literal `literal`;
* a self call in tail position is `selfTail` at `SelfTailSite.ofCheck`, the header of `lean_box`
  of the inline-closure header and the checks `spinesPassed` and `movedArguments` by the kernel;
* a `cases` block on a local of the spines is `objectCasesSpine`, any other `scalarIf` or `scalarSwitch` according to the emitted C;
* a constructor with owned fields moves them to its result via `constructorOwned`;
* a return uses `ret`. A terminal constructor uses `returnConstructor` or `returnScalar`. -/
def tailsReady (setup : TailsSetup) (owned borrowed : Expr) (room : Nat) (code : Expr) :
    TermElabM Expr :=
  tailsPath setup owned borrowed room code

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
    | .ctor info .. =>
      if let .return x := next then
        if x == declaration.fvarId then some (false, false) else none
      else if info.size > 0 then tailsShape self next else none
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
def tailsPremise (room : Nat) (recursive : Bool := true) : String :=
  s!"{premise}; the closure applications keep the caller's locals ready (ApplicationsKeepReady), \
    the values that they do not reach (ApplicationsKeepUnreached) and the payloads that the \
    caller's frame reaches (ApplicationsKeepFrameShapes)" ++ if recursive then
    s!"; every run of the body makes its calls from heaps whose counts have room for {room} \
      increment(s) (Closing.SelfTailCallsFrom at Closing.HeapCountsFit {room})"
  else ""

/-- The route for a body of the line route at the inline-closure header with self calls in tail
position (see the module documentation): it adds `f.certified.inline_closure`, the theorem
`f.certified.body_ready`, `ClosureCasesReadyOn … true …` of the body over the generated callee of its
declaration for every call relation `call` under the premises `ApplicationsKeepReady`,
`ApplicationsKeepUnreached` and `ApplicationsKeepFrameShapes` of `MatchedApplyClosure call`
(`tailsReady`, on owned and recursively forwarded object parameters, at the spines `tailsSpines`
and the room `tailsRoom`), and `f.certified.refines`, the claim of
`headerEntryClosureTailsRefinesTo` at the reached memories (`initialClaim`), with the premises
`pointers` and `restrict` (`Closing.SelfTailCallsFrom`) of that theorem. It throws when a step of
the body is not one that `tailsReady` takes. For a nonrecursive helper the
no-call check discharges the restart premise. -/
def certifyTails (hooks : Module.Hooks) (context : Context) (recursive : Bool := true) :
    TermElabM Outcome := do
  unless context.header && context.line && context.papTargetsE?.isNone do
    throwError "tails: {context.f} is not of the line route at the inline-closure header"
  let ns := context.refinesName.getPrefix
  let params ← Body.listElements (← mkAppM ``Array.toList
    #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[context.paramsE]]])
  let (lets, room, first) ← tailsBudget context.codeE 0
  let counts := first.any (· < room)
  let countScope := if counts then " Closure applications must preserve counts (ApplicationsKeepCounts)." else ""
  let (spinesE, forwarded) ← if recursive then tailsInputs context.f params lets
    else do pure (← parameterSpines params context.codeE, ({} : NameSet))
  -- A logical reference reserved by the caller also covers a borrowed
  -- fallback. The generated claim requires ArgumentsReady for it.
  let mut keptNames := #[]
  for param in params do
    if (← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
          (← mkAppM ``Param.type #[param]))) then
      let name ← tailsName (← mkAppM ``Param.fvarId #[param])
      if forwarded.contains name || !(← Body.kernelTrue (← mkAppM ``Param.borrow #[param])) then
        keptNames := keptNames.push name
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
  let claim := mkAppN (mkConst ``Closing.Input.CalleeEntryReady.headerEntryClosureTailsRefinesToExits)
    #[mkConst ``Bool.true, context.inputE, mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady)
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
      fun keepsShapes =>
  withLocalDeclD `returnsConstructors (mkApp (mkConst ``ApplicationsReturnConstructors) applications)
      fun returnsConstructors => do
    let bodyReadyType ← instantiateMVars (← inferType bodyReadyPremise)
    let arguments := bodyReadyType.getAppArgs
    unless bodyReadyType.isAppOfArity ``ClosureCasesReadyOn 29 do
      throwError "tails: unexpected statement of {claim}"
    let (certificate, program, runtime) := (arguments[7]!, arguments[8]!, arguments[9]!)
    let proof ← tailsReady
      { parameters := arguments.extract 0 21 ++ #[arguments[28]!, arguments[27]!], self := context.f, program,
        certificate, built, spines := spinesE,
        layer := ← objectTagLayer program runtime certificate built, keeps, keepsUnreached,
        keepsShapes, returnsConstructors }
      arguments[21]! arguments[22]! room context.codeE
    -- Do not impose constructor results on loops that only unbox scalars.
    let matched := proof.containsFVar returnsConstructors.fvarId!
    let shapeScope := if matched then
        " Matched applications must return constructors (ApplicationsReturnConstructors)."
      else ""
    let scope := tailsPremise room recursive ++ countScope ++ shapeScope
    let binders := #[call, keeps, keepsUnreached, keepsShapes] ++
      (if matched then #[returnsConstructors] else #[])
    let bodyHeartbeats ← hooks.addTheorem context.bodyReadyName
      (← mkForallFVars binders bodyReadyType) (← mkLambdaFVars binders proof)
      s!"The body `{ns ++ `code}` of `{context.f}`, whose paths end in returns or self calls in \
        tail position, is certified by `ClosureCasesReadyOn … true …` over the generated callee of \
        its declaration on the line route at the inline-closure header, for every call relation \
        `call`, under the premises `ApplicationsKeepReady`, `ApplicationsKeepUnreached` and \
        `ApplicationsKeepFrameShapes` of `MatchedApplyClosure call`: one constructor per step, \
        `selfTail` per self call, at the room {room} of its increments.{countScope}{shapeScope}"
    let (conclusion, initial) := initialClaim true context.inputE (some (inlineName, ()))
      conclusion
    let outer := #[call, code, callees, reads, results, keeps, keepsUnreached, keepsShapes,
      pointers] ++ (if recursive then #[restrict] else #[]) ++
      (if matched then #[returnsConstructors] else #[])
    -- In a helper without full calls the kernel checks that there are no
    -- restarts, so the wrapper needs only the initial count budget.
    let budget ← if recursive then pure restrict else do
      let args := (← inferType restrict).getAppArgs
      pure (mkAppN (mkConst ``Closing.SelfTailCallsFrom.of_noCalls)
        (args.push (← mkEqRefl (mkConst ``Bool.true))))
    let proof := initial (mkAppN claim (#[call, code, noFunctions, callees, reads, results,
      pointers, budget, mkAppN (mkConst context.bodyReadyName) binders]))
    let refinesHeartbeats ← hooks.addTheorem context.refinesName
      (← mkForallFVars outer conclusion) (← mkLambdaFVars outer proof)
      s!"The Clight function of the input `{ns ++ `input}` refines the impure LCNF body of the \
        declaration of `{context.f}`, whose paths end in returns or self calls in tail position, \
        from every caller whose memory has the counts and the closure blocks of the source heap \
        (`headerEntryClosureTailsRefinesTo`, claim level 1 with the premises {scope})."
    let restart ← if recursive then addRestart? hooks context.refinesName (ns ++ `refines_restart)
      else pure #[]
    return { increments := room, premise := scope,
             theorems := #[(inlineName, inlineHeartbeats), (context.bodyReadyName, bodyHeartbeats),
               (context.refinesName, refinesHeartbeats)] ++ restart }

/-- When `run`, `certifyTails`, or `none` with the environment restored when it throws; `none`
otherwise. -/
def tails? (hooks : Module.Hooks) (context : Context) (run : Bool) :
    TermElabM (Option Outcome) := do
  unless run do return none
  let env ← getEnv
  try some <$> certifyTails hooks context
  catch _ => setEnv env; pure none

end CertiLean.Tactic.Certify.Counted
