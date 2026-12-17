/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.ClosureContractLet
import CertiLean.Runtime.Contract.ClosureNatSubCases
import CertiLean.Tactic.Certify.PathsHead

/-!
# `Nat.sub` results held across object `cases` blocks

The counted route of `certilean` reads a body after its contract prefix as an owned head
(`ownedReady`), whose `Nat.sub` lets stand right before the closure application that consumes
them. This module reads a body whose `Nat.sub` result is held across decrements, increments, field
projections and `cases` blocks on tagged locals up to the closure applications that consume it,
and builds its proof of `ClosureCasesReadyOn`:

* `BigTree` and `bigTree`: the code after a `Nat.sub` let as a tree of the constructors of
  `ClosureBigCasesReadyOn`: `cases` blocks on tagged locals, nonpersistent increments, releases
  `dec x 1 c false k` (`k` none or a field count), field projections, and the closure applications that consume the result
  (`natApplication?`), each with the steps of the body after it (`leafSteps`);
* `NatTree` and `natTree`: a body as a tree of `cases` blocks on scalar discriminants and on
  tagged locals, releases, natural literals, nonpersistent increments, field projections and calls
  of comparisons of the contract registry before
  a `Nat.sub` let whose result such a tree holds (`natSub`), or other bodies (`leaf`);
* `NatTree.room`, `NatTree.rooms`, `NatTree.locals`, `NatTree.applied`, `NatTree.natSubs` and
  `NatTree.contracts`: the room of the tree, whether a closure application sits above room `0`,
  the locals that it releases and those that it consumes, those that its closure applications
  consume at any depth, whether it has a `Nat.sub` let, and its contract calls;
* `natTreeHead?`: the tree of a body at its parameters of object type that its blocks inspect,
  when it has a `Nat.sub` let, and `withTreeContracts`: the contract calls of a prefix and of a
  tree, one per function;
* `natReady`: the proof of `ClosureCasesReadyOn` of such a tree: `scalarIf` or `objectCases`,
  `decrementOwned` or `decrementOwnedKnown` (after `forget` of a released tagged local),
  `natural`, `increment`, `projection` and `ClosureCasesReadyOn.contractLet_of_check` per block,
  release, literal, increment, projection and contract call,
  `ClosureCasesReadyOn.natSub_of_check` per `Nat.sub` let
  (at the first target of the call table that the kernel accepts) over `bigReady` of its tree
  (`ClosureBigCasesReadyOn.objectCases`, `increment`, `decrementOwned`, `projection`, `applyBig`
  and `decrementOwnedKnown`), and `owned` of the proof of `ClosureOwnedBodyReady` of each other body (`leafReady`,
  widened to the room).

The kernel checks every proof that these functions build.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The code after a `Nat.sub` let as a tree of the constructors of `ClosureBigCasesReadyOn`
(`bigTree`): a `cases` block on a tagged local (its type name, result type, discriminant and
alternatives, with the tree of each alternative's body), a nonpersistent increment, a release
`dec x 1 c false k` (`k` none or a field count below `2 ^ 32`) or a field projection before a
subtree, or a closure application that
consumes the result (its declaration, the body after it, the closure, the arguments and their
number), with the body after it, its steps and the body after those (`leafSteps`). -/
inductive BigTree where
  | cases (typeName resultType discriminant alternatives : Expr) (arms : Array (Expr × BigTree))
  | increment (objectId count check next : Expr) (rest : BigTree)
  | release (objectId check objects next : Expr) (rest : BigTree)
  | projection (declaration next objectId index : Expr) (rest : BigTree)
  | apply (application next closure arguments : Expr) (size : Nat) (steps : Array ClosureStep)
      (tail : Expr)

instance : Inhabited BigTree := ⟨.apply default default default default 0 #[] default⟩

/-- A body as a tree in front of `Nat.sub` lets whose results `BigTree`s hold (`natTree`): a
`cases` block on a scalar discriminant (`scalarIf`), a release `dec x 1 c false o` (`o` no field
count or one below `2 ^ 32`) or the `let` of a natural literal before a subtree, a `Nat.sub` let
(its declaration, the body after it and its arguments) with the tree of the body after it,
another body (`leaf`, as `leafSteps` reads it), a `cases` block on a tagged local
(`objectCases`), or a nonpersistent increment, a field projection or a call of a comparison of
the contract registry (its declaration, the body after it and the function) before a subtree. -/
inductive NatTree where
  | scalarIf (typeName resultType discriminant alternatives : Expr)
      (arms : Array (Expr × NatTree))
  | release (objectId check objects next : Expr) (rest : NatTree)
  | natural (declaration next literal : Expr) (rest : NatTree)
  | natSub (declaration next values : Expr) (big : BigTree)
  | leaf (code : Expr) (steps : Array ClosureStep) (tail : Expr)
  | objectCases (typeName resultType discriminant alternatives : Expr)
      (arms : Array (Expr × NatTree))
  | increment (objectId count check next : Expr) (rest : NatTree)
  | projection (declaration next objectId index : Expr) (rest : NatTree)
  | contractLet (declaration next : Expr) (function : Name) (rest : NatTree)

instance : Inhabited NatTree := ⟨.leaf default #[] default⟩

/-- The local of the impure `let` declaration `declaration`. -/
def letFVarId (declaration : Expr) : Expr :=
  mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration

/-- The name of the local `fvarId`, as the kernel reduces it. -/
def localName? (fvarId : Expr) : MetaM (Option Name) :=
  Body.decodeName (mkApp (mkConst ``FVarId.name) fvarId)

/-- The code `code` after a `Nat.sub` let of result `big` as a `BigTree` at the tagged locals of
the names `tagged`; it throws at any other step. -/
partial def bigTree (callees : List Name) (tagged : Array Name) (big code : Expr) :
    MetaM BigTree := do
  if let some (application, next, closure, arguments, size) ← natApplication? code big then
    let (steps, tail) ← leafSteps true callees next
    return .apply application next closure arguments size steps tail
  let head ← Body.kernelWhnf code
  match head.getAppFnArgs with
  | (``Code.inc, #[_, objectId, count, check, persistent, next, _]) =>
    let .lit (.natVal value) ← Body.kernelWhnf count
      | throwError "counted: an increment by a count that is not a literal"
    unless value ≤ 0x10000 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do
      throwError "counted: an increment that holds a Nat.sub result is persistent or too large"
    return .increment objectId count check next (← bigTree callees tagged big next)
  | (``Code.dec, _) =>
    let some (.decrement objectId check objects next, _) ← releaseStep? head
      | throwError "counted: a decrement that holds a Nat.sub result is no release"
    let objects ← Body.kernelWhnf objects
    unless objects.isAppOf ``Option.none do
      let (``Option.some, #[_, count]) := objects.getAppFnArgs
        | throwError "counted: unexpected object count {objects}"
      let .lit (.natVal value) ← Body.kernelWhnf count
        | throwError "counted: a release by an object count that is not a literal"
      unless value < 2 ^ 32 do throwError "counted: a release by an object count of {value}"
    return .release objectId check objects next (← bigTree callees tagged big next)
  | (``Code.let, #[_, declaration, next]) =>
    let value ← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure)
      declaration)
    let (``LetValue.oproj, #[_, index, objectId, _]) := value.getAppFnArgs
      | throwError "counted: a let that holds a Nat.sub result is no projection"
    return .projection declaration next objectId (← Body.kernelWhnf index)
      (← bigTree callees tagged big next)
  | (``Code.cases, #[_, cases]) =>
    let #[_, typeName, resultType, discriminant, alternativesArray] :=
        (← Body.kernelWhnf cases).getAppArgs
      | throwError "counted: unexpected cases block {cases}"
    unless (← localName? discriminant).any tagged.contains do
      throwError "counted: a cases block that holds a Nat.sub result is not on a tagged local"
    let alternatives ← mkAppM ``Array.toList #[alternativesArray]
    let mut arms := #[]
    for alternative in ← Body.listElements alternatives do
      arms := arms.push (alternative,
        ← bigTree callees tagged big (← mkAppM ``Alt.getCode #[alternative]))
    return .cases typeName resultType discriminant alternatives arms
  | _ => throwError "counted: a step that holds a Nat.sub result is no increment, release, \
      projection, cases block or closure application that consumes it"

/-- The body `code` as a `NatTree` at the tagged locals of the names `tagged`: a release
(`releaseStep?`, with no field count or one below `2 ^ 32`) or a natural literal below
`UInt32.size` with an object-represented destination before a subtree that is not a leaf, a
`Nat.sub` let that no closure application consumes right after it (`natApplication?`) whose
result the body after it holds (`bigTree`), a `cases` block with an arm that is not a leaf
(`scalarIf` on an untagged local, `objectCases` on a tagged one), a nonpersistent increment by at
most `0x10000`, a field projection with an object type or a call of a comparison of the contract
registry (`CallResultType.contractNames`) before a subtree that is not a leaf, or a leaf of its
steps (`leafSteps`). -/
partial def natTree (callees : List Name) (tagged : Array Name) (code : Expr) : MetaM NatTree := do
  let head ← Body.kernelWhnf code
  if let some (.decrement objectId check objects next, _) ← releaseStep? head then
    let objects ← Body.kernelWhnf objects
    let fits : Bool ← match objects.getAppFnArgs with
      | (``Option.some, #[_, count]) => do
        let .lit (.natVal value) ← Body.kernelWhnf count | pure false
        pure (value < 2 ^ 32)
      | _ => pure (objects.isAppOf ``Option.none)
    if fits then
      let rest ← natTree callees tagged next
      unless rest matches .leaf .. do return .release objectId check objects next rest
  if let (``Code.inc, #[_, objectId, count, check, persistent, next, _]) := head.getAppFnArgs then
    if let .lit (.natVal value) ← Body.kernelWhnf count then
      if value ≤ 0x10000 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false then
        let rest ← natTree callees tagged next
        unless rest matches .leaf .. do return .increment objectId count check next rest
  if let (``Code.let, #[_, declaration, next]) := head.getAppFnArgs then
    let value ← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure)
      declaration)
    match value.getAppFnArgs with
    | (``LetValue.lit, #[_, literalValue]) =>
      if let (``LitValue.nat, #[literal]) := (← Body.kernelWhnf literalValue).getAppFnArgs then
        if let .lit (.natVal literal) ← Body.kernelWhnf literal then
          if literal < UInt32.size && (← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
              (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration))) then
            let rest ← natTree callees tagged next
            unless rest matches .leaf .. do
              return .natural declaration next (mkRawNatLit literal) rest
    | (``LetValue.fap, #[_, function, values, _]) =>
      let result := letFVarId declaration
      let name ← Body.decodeName function
      if name == some ``Nat.sub then
        if (← natApplication? next result).isNone then
          try return .natSub declaration next values (← bigTree callees tagged result next)
          catch _ => pure ()
      if let some name := name then
        if CallResultType.contractNames.contains (Source.canonical name) then
          let rest ← natTree callees tagged next
          unless rest matches .leaf .. do return .contractLet declaration next name rest
    | (``LetValue.oproj, #[_, index, objectId, _]) =>
      if ← Body.kernelTrue (mkApp (mkConst ``EmitC.Direct.isObjectType)
          (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration)) then
        let rest ← natTree callees tagged next
        unless rest matches .leaf .. do
          return .projection declaration next objectId (← Body.kernelWhnf index) rest
    | _ => pure ()
  if let (``Code.cases, #[_, cases]) := head.getAppFnArgs then
    if let #[_, typeName, resultType, discriminant, alternativesArray] :=
        (← Body.kernelWhnf cases).getAppArgs then
      let alternatives ← mkAppM ``Array.toList #[alternativesArray]
      let mut arms := #[]
      for alternative in ← Body.listElements alternatives do
        arms := arms.push (alternative,
          ← natTree callees tagged (← mkAppM ``Alt.getCode #[alternative]))
      unless arms.all (·.2 matches .leaf ..) do
        if (← localName? discriminant).any tagged.contains then
          return .objectCases typeName resultType discriminant alternatives arms
        return .scalarIf typeName resultType discriminant alternatives arms
  let (steps, tail) ← leafSteps true callees code
  return .leaf code steps tail

/-- The count of the increment by `count`, a literal. -/
def countValue (count : Expr) : MetaM Nat := do
  let .lit (.natVal value) ← Body.kernelWhnf count
    | throwError "counted: an increment by a count that is not a literal"
  return value

/-- The room of the tree `tree`: the counts of its increments on each path, then the room of the
owned head of the body after each application (`ownedRoom`), the largest over its arms. -/
partial def BigTree.room : BigTree → MetaM Nat
  | .cases _ _ _ _ arms => arms.foldlM (init := 0) fun room (_, arm) => return max room (← arm.room)
  | .increment _ count _ _ rest => return (← countValue count) + (← rest.room)
  | .release _ _ _ _ rest | .projection _ _ _ _ rest => rest.room
  | .apply _ _ _ _ _ steps _ => ownedRoom (ownedPrefix steps)

/-- The room of the tree `tree`: the largest room of its `BigTree`s and of the owned heads of its
leaves (`ownedRoom`). -/
partial def NatTree.room : NatTree → MetaM Nat
  | .scalarIf _ _ _ _ arms => arms.foldlM (init := 0) fun room (_, arm) => return max room (← arm.room)
  | .release _ _ _ _ rest | .natural _ _ _ rest => rest.room
  | .natSub _ _ _ big => big.room
  | .leaf _ steps _ => ownedRoom (ownedPrefix steps)
  | .objectCases _ _ _ _ arms =>
    arms.foldlM (init := 0) fun room (_, arm) => return max room (← arm.room)
  | .increment _ count _ _ rest => return (← countValue count) + (← rest.room)
  | .projection _ _ _ _ rest | .contractLet _ _ _ rest => rest.room

/-- Whether a closure application of the tree `tree` at the room `room` sits above room `0`, or an
increment follows an application in the owned head of a body after one (`incrementAfterApply`). -/
partial def BigTree.rooms (room : Nat) : BigTree → MetaM Bool
  | .cases _ _ _ _ arms => arms.anyM fun (_, arm) => arm.rooms room
  | .increment _ count _ _ rest => do rest.rooms (room - (← countValue count))
  | .release _ _ _ _ rest | .projection _ _ _ _ rest => rest.rooms room
  | .apply _ _ _ _ _ steps _ => return 0 < room || incrementAfterApply false (ownedPrefix steps).toList

/-- `BigTree.rooms` of the trees of `tree` at its room (`NatTree.room`), or an increment after an
application in the owned head of a leaf. -/
partial def NatTree.rooms (room : Nat) : NatTree → MetaM Bool
  | .scalarIf _ _ _ _ arms => arms.anyM fun (_, arm) => arm.rooms room
  | .release _ _ _ _ rest | .natural _ _ _ rest => rest.rooms room
  | .natSub _ _ _ big => big.rooms room
  | .leaf _ steps _ => return incrementAfterApply false (ownedPrefix steps).toList
  | .objectCases _ _ _ _ arms => arms.anyM fun (_, arm) => arm.rooms room
  | .increment _ count _ _ rest => do rest.rooms (room - (← countValue count))
  | .projection _ _ _ _ rest | .contractLet _ _ _ rest => rest.rooms room

/-- The locals that the tree `tree` releases and those that its closure applications consume
(`natConsumed` at the result `big`), with those of the owned heads of the bodies after them
(`headReleased`, `headConsumed`), in order. -/
partial def BigTree.locals (big : Expr) : BigTree → MetaM (Array Expr × Array Expr)
  | .cases _ _ _ _ arms => arms.foldlM (init := (#[], #[])) fun (released, consumed) (_, arm) => do
    let (armReleased, armConsumed) ← arm.locals big
    return (released ++ armReleased, consumed ++ armConsumed)
  | .increment _ _ _ _ rest | .projection _ _ _ _ rest => rest.locals big
  | .release objectId _ _ _ rest => do
    let (released, consumed) ← rest.locals big
    return (#[objectId] ++ released, consumed)
  | .apply _ _ closure arguments _ steps _ => do
    let head := ownedPrefix steps
    return (headReleased head,
      #[closure] ++ (← natConsumed big arguments).1.toArray ++ (← headConsumed head))

/-- The locals that the tree `tree` releases and those that it consumes (`BigTree.locals`, and
`headReleased`, `headConsumed` of the owned heads of its leaves), in order. -/
partial def NatTree.locals : NatTree → MetaM (Array Expr × Array Expr)
  | .scalarIf _ _ _ _ arms => arms.foldlM (init := (#[], #[])) fun (released, consumed) (_, arm) => do
    let (armReleased, armConsumed) ← arm.locals
    return (released ++ armReleased, consumed ++ armConsumed)
  | .release objectId _ _ _ rest => do
    let (released, consumed) ← rest.locals
    return (#[objectId] ++ released, consumed)
  | .natural _ _ _ rest => rest.locals
  | .natSub declaration _ _ big => big.locals (letFVarId declaration)
  | .leaf _ steps _ => do
    let head := ownedPrefix steps
    return (headReleased head, ← headConsumed head)
  | .objectCases _ _ _ _ arms =>
    arms.foldlM (init := (#[], #[])) fun (released, consumed) (_, arm) => do
      let (armReleased, armConsumed) ← arm.locals
      return (released ++ armReleased, consumed ++ armConsumed)
  | .increment _ _ _ _ rest | .projection _ _ _ _ rest | .contractLet _ _ _ rest => rest.locals

/-- The locals that the closure applications of the tree `tree` consume, at any depth: those of
its `BigTree`s (`BigTree.locals`) and of every application in its leaves (`headConsumed` at
`all`). -/
partial def NatTree.applied : NatTree → MetaM (Array Expr)
  | .scalarIf _ _ _ _ arms | .objectCases _ _ _ _ arms =>
    arms.foldlM (init := #[]) fun applied (_, arm) => return applied ++ (← arm.applied)
  | .release _ _ _ _ rest | .natural _ _ _ rest | .increment _ _ _ _ rest
  | .projection _ _ _ _ rest | .contractLet _ _ _ rest => rest.applied
  | .natSub declaration _ _ big => return (← big.locals (letFVarId declaration)).2
  | .leaf _ steps _ => headConsumed steps (all := true)

/-- Whether the tree `tree` has a `Nat.sub` let. -/
partial def NatTree.natSubs : NatTree → Bool
  | .scalarIf _ _ _ _ arms => arms.any (·.2.natSubs)
  | .release _ _ _ _ rest | .natural _ _ _ rest => rest.natSubs
  | .natSub .. => true
  | .leaf .. => false
  | .objectCases _ _ _ _ arms => arms.any (·.2.natSubs)
  | .increment _ _ _ _ rest | .projection _ _ _ _ rest | .contractLet _ _ _ rest => rest.natSubs

/-- The contract calls of the tree `tree` (`ClosureStep.contractLet`), in order. -/
partial def NatTree.contracts : NatTree → Array ClosureStep
  | .scalarIf _ _ _ _ arms | .objectCases _ _ _ _ arms =>
    arms.foldl (init := #[]) fun contracts (_, arm) => contracts ++ arm.contracts
  | .release _ _ _ _ rest | .natural _ _ _ rest | .increment _ _ _ _ rest
  | .projection _ _ _ _ rest => rest.contracts
  | .natSub .. | .leaf .. => #[]
  | .contractLet declaration next function rest =>
    #[.contractLet declaration next function] ++ rest.contracts

/-- The steps `steps` of a contract prefix, then the contract calls of the tree `tree?`
(`NatTree.contracts`) of the functions that no step before them calls, in order. -/
def withTreeContracts (steps : Array ClosureStep) (tree? : Option NatTree) : Array ClosureStep :=
  ((tree?.map (·.contracts)).getD #[]).foldl (init := steps) fun steps step =>
    match step with
    | .contractLet _ _ name =>
      if steps.any fun | .contractLet _ _ other => other == name | _ => false then steps
      else steps.push step
    | _ => steps

/-- The tree (`natTree`) of the body `code` of the declaration `declaration` and the names of its
tagged parameters, those of object type (`EmitC.Direct.isObjectType`) that its blocks inspect
(`blockDiscriminants`), when the tree has a `Nat.sub` let (`NatTree.natSubs`); `none`
otherwise. -/
def natTreeHead? (callees : List Name) (declaration code : Expr) :
    MetaM (Option (NatTree × Array Name)) := do
  let params ← Body.listElements (← mkAppM ``Array.toList
    #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[declaration]]])
  let (discriminants, _) ← blockDiscriminants code
  let mut tagged := #[]
  for param in params do
    let some name ← Body.decodeName
        (mkApp (mkConst ``FVarId.name) (← mkAppM ``Param.fvarId #[param]))
      | continue
    if discriminants.contains name && !tagged.contains name && (← Body.kernelTrue
        (mkApp (mkConst ``EmitC.Direct.isObjectType) (← mkAppM ``Param.type #[param]))) then
      tagged := tagged.push name
  let tree ← natTree callees tagged code
  return if tree.natSubs then some (tree, tagged) else none

/-- What `natReady` builds its proofs at: the parameters of `ClosureOwnedBodyReady` (`owned`, 16)
and of `ClosureCasesReadyOn` (`cases`, 21, whose last one is the Nat call map), the program, the
certificate, the build of the inline-closure header, the arities of the primitives, the premise
of the closure applications, the profile, call table and number of targets of the contract calls,
the object-tag layer, and the builders of `cases` blocks (`casesReady`), of closure bodies
(`stepsReady`, `armReady`) and of scalar blocks in owned heads (`branchReady`). -/
structure NatContext where
  owned : Array Expr
  cases : Array Expr
  program : Expr
  certificate : Expr
  built : Expr
  globals : Expr
  keeps? : Option Expr
  profile : Expr
  module : Expr
  targets : Nat
  layer : Expr
  casesReady : Expr → Nat → List (Expr × Expr) → TermElabM Expr
  stepsReady : Array ClosureStep → Expr → TermElabM Expr
  armReady : Array ClosureStep → Expr → TermElabM Expr
  branchReady : Array Expr → Expr → Expr → Expr → Expr → List (Expr × Expr) → TermElabM Expr

/-- The Nat call map of the context. -/
def NatContext.contracts (context : NatContext) : Expr := context.cases[20]!

/-- The header boundary and the base primitives of the profile of the context, a `BodyProfile`. -/
def NatContext.profileBase (context : NatContext) : MetaM (Expr × Expr) := do
  let profileType ← whnfR (← inferType context.profile)
  unless profileType.isAppOfArity ``BodyProfile 5 do
    throwError "counted: unexpected profile {profileType}"
  let profileArgs := profileType.getAppArgs
  return (profileArgs[3]!, profileArgs[4]!)

/-- The proof of `ClosureOwnedBodyReady` at the Nat call map of the context, from the owned and
borrowed locals `owned` and `borrowed`, at the room `room`, of the body `code` with the steps
`steps` and the body `tail` after them (`leafSteps`): `ClosureOwnedBodyReady.closure` of
`stepsReady` when its owned head (`ownedPrefix`) is empty, `ownedReady` of the head at the call
table of the context otherwise, widened to `room` (`ClosureOwnedBodyReady.widen`). -/
def leafReady (context : NatContext) (owned borrowed : Expr) (room : Nat)
    (code : Expr) (steps : Array ClosureStep) (tail : Expr) : TermElabM Expr := do
  let head := ownedPrefix steps
  let rest := context.stepsReady (steps.extract head.size steps.size) tail
  let (proof, leafRoom) ←
    if head.isEmpty then do
      pure (← ownedClosureReady context.owned owned borrowed code (← rest) context.contracts, 0)
    else
      ownedReady context.owned context.program context.certificate context.built owned borrowed
        context.globals context.keeps? head rest context.armReady context.branchReady
        (nats? := some context.contracts)
        (natCalls? := some (context.profile, context.module, context.targets))
  if leafRoom == room then return proof
  unless leafRoom ≤ room do
    throwError "counted: a body at room {leafRoom} below a block at room {room}"
  return mkAppN (mkConst ``ClosureOwnedBodyReady.widen)
    (context.owned ++ #[← ownedAfterDefault, context.contracts, owned, borrowed,
      mkNatLit leafRoom, mkNatLit room, code,
      ← mkDecideProof (← mkLe (mkNatLit leafRoom) (mkNatLit room)), proof])

/-- The proof of `ClosureBigCasesReadyOn` at the Nat call map of the context and the result `big`
of a `Nat.sub` let, at the last index `after`, from the owned and borrowed locals `owned` and
`borrowed` at the room `room` and the tagged locals `tagged`, of the tree `tree`: a block is
`objectCases` (`casesReady`, its discriminant tagged by `memberProof`, at the object-tag layer), an
increment `increment` at the room less its count (the ownership header of the build, its local
owned or borrowed by `sourceProof`), a release `decrementOwned` at the tagged locals still owned
after it (`memberProof`), `decrementOwnedKnown` with a field count (below `2 ^ 32` by `decide`), a
projection `projection` (the generated-main projection identifiers, its
source by `sourceProof`, its local fresh by `decide`), and an application `applyBig` (the premises
of `ClosureOwnedBodyReady.apply`, its consumed locals by `natConsumed` and `ownedErase`, their order
by `natOrderPerm`, the premise of the context by `applyKeeps`) of `leafReady` of the body after
it. -/
partial def bigReady (context : NatContext) (big after owned borrowed : Expr) (room : Nat)
    (tagged : Expr) (tree : BigTree) : TermElabM Expr := do
  let parameters := context.owned ++ #[context.contracts, big]
  let nilE ← mkListLit (mkConst ``FVarId) []
  let roomE := mkNatLit room
  let includes ← closureDataIncludes (← Term.exprToSyntax context.program) true context.owned[9]?
  let builtS ← Term.exprToSyntax context.built
  let ready := bigReady context big after
  match tree with
  | .cases typeName resultType discriminant alternatives arms =>
    let some member ← memberProof discriminant tagged
      | throwError "counted: the discriminant {discriminant} of a cases block is not tagged"
    let armProofs ← arms.toList.mapM fun (alternative, arm) => do
      return (alternative, ← ready owned borrowed room tagged arm)
    context.casesReady (mkAppN (mkConst ``ClosureBigCasesReadyOn.objectCases)
      (parameters ++ #[after, owned, borrowed, roomE, tagged, discriminant, typeName, resultType,
        alternatives, member, context.layer])) 3 armProofs
  | .increment objectId count check next rest =>
    let value ← countValue count
    unless value ≤ room do throwError "counted: an increment by {value} at room {room}"
    let nextReady ← ready (← mkAppM ``HAppend.hAppend
      #[← mkAppM ``List.replicate #[count, objectId], owned]) borrowed (room - value) tagged rest
    letReady ``ClosureBigCasesReadyOn.increment parameters
      #[after, owned, borrowed, mkNatLit (room - value), tagged, objectId, count, check, next]
      #[← `(($includes).refCount),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $builtS))]
      #[mkDecideProof, sourceProof objectId owned borrowed] nextReady
  | .release objectId check objects next rest =>
    let erased ← mkAppM ``List.erase #[owned, objectId]
    let mut kept := #[]
    for taggedLocal in ← Body.listElements tagged do
      if let some member ← memberProof taggedLocal erased then
        kept := kept.push (taggedLocal, member)
    let keptE ← mkListLit (mkConst ``FVarId) (kept.map (·.1)).toList
    let nextReady ← ready erased nilE room keptE rest
    let memberProofs : Array (Expr → MetaM Expr) :=
      #[fun _ => do
          let some member ← memberProof objectId owned
            | throwError "counted: the released local {objectId} is not owned"
          return member,
        fun type => do
          let members ← kept.toList.mapM fun (taggedLocal, _) => do
            let some member ← memberProof taggedLocal tagged
              | throwError "counted: the kept local {taggedLocal} is not tagged"
            return (taggedLocal, member)
          Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) members,
        fun type => do
          Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) kept.toList]
    let terms := #[← `(⟨fun step => step, fun step => step⟩),
      ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
      ← `(($includes).refCount)]
    match (← Body.kernelWhnf objects).getAppFnArgs with
    | (``Option.some, #[_, count]) =>
      letReady ``ClosureBigCasesReadyOn.decrementOwnedKnown parameters
        #[after, owned, borrowed, roomE, tagged, keptE, objectId, check, count, next] terms
        (#[mkDecideProof] ++ memberProofs) nextReady
    | _ =>
      letReady ``ClosureBigCasesReadyOn.decrementOwned parameters
        #[after, owned, borrowed, roomE, tagged, keptE, objectId, check, next] terms memberProofs
        nextReady
  | .projection declaration next objectId index rest =>
    let nextReady ← ready owned (← mkAppM ``List.cons #[letFVarId declaration, borrowed]) room
      tagged rest
    letReady ``ClosureBigCasesReadyOn.projection parameters
      #[after, owned, borrowed, roomE, tagged, declaration, next, index, objectId]
      #[← `(rfl),
        ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
          $(← Term.exprToSyntax context.certificate) [] $builtS)]
      #[reflOfEquation, reflOfEquation, reflOfEquation,
        fun type => sourceProof objectId owned borrowed type,
        mkDecideProof, mkDecideProof, mkDecideProof] nextReady
  | .apply application next closure arguments size steps tail =>
    let some keeps := context.keeps?
      | throwError "counted: a closure application of a Nat.sub result without its premise"
    let (keepsReady, rooms) ← applyKeeps keeps room true
    let (consumed, order) ← natConsumed big arguments
    let (rest, perm) ← ownedErase owned (closure :: consumed)
    let (arityE, header, argumentTypes) ← applyHeader context.built size
    let orderPerm ← natOrderPerm big consumed order
    let nextReady ← leafReady context (← mkAppM ``List.cons #[letFVarId application, rest]) nilE
      room next steps tail
    letReady ``ClosureBigCasesReadyOn.applyBig parameters
      #[after, owned, borrowed, roomE, tagged, application, next, closure, arguments, arityE,
        ← mkListLit (mkConst ``FVarId) consumed, rest, ← mkListLit (mkConst ``FVarId) order] #[]
      #[header, reflOfEquation, reflOfEquation, reflOfEquation, mkDecideProof, argumentTypes,
        erasedBoxProof context.built, fun _ => pure orderPerm, reflOfEquation, fun _ => pure perm,
        mkDecideProof, fun _ => pure keepsReady, rooms] nextReady

/-- The first target of the call table of the context whose call check `BodyModule.checkCall`
the kernel reduces to `true` at the `let` `declaration` and the body `next` after it. -/
def natSubIndex (context : NatContext) (declaration next : Expr) : MetaM Nat := do
  for index in [0:context.targets] do
    let check ← mkAppM ``BodyModule.checkCall #[context.profile, context.module,
      context.owned[11]!, context.owned[14]!, mkNatLit index, declaration, next]
    if ← Body.kernelTrue check then return index
  throwError "counted: no target of the call table takes the Nat.sub let"

/-- The proof of `ClosureCasesReadyOn` at the parameters of the context, the last index `after`
and no shared local, from the owned and borrowed locals `owned` and `borrowed` at the room `room`
and the tagged locals `tagged`, of the tree `tree`: a block is `scalarIf` (`casesReady`, with its
`4` premises) or `objectCases` (its discriminant tagged by `memberProof`, at the object-tag
layer), a release `decrementOwned`, or `decrementOwnedKnown` with a field count (below `2 ^ 32`
by `decide`), at the tagged locals still owned after it (`memberProof`), after `forget` of the
others, an increment `increment` at the room less its count, a projection `projection` (as in
`bigReady`), a natural literal `natural` (the literal header of the build, the literal steps
`prims_withPartialApply_literalRefinement` at the arities), a `Nat.sub` let
`ClosureCasesReadyOn.natSub_of_check` (`natSubIndex`, the call and freshness checks by the kernel)
of `bigReady` of its tree, a contract call `ClosureCasesReadyOn.contractLet_of_check` at the
profile and call table of the context (the call and freshness checks by the kernel), and a leaf
`owned` of `leafReady`. -/
partial def natReady (context : NatContext) (after owned borrowed : Expr) (room : Nat)
    (tagged : Expr) (tree : NatTree) : TermElabM Expr := do
  let parameters := context.cases
  let nilE ← mkListLit (mkConst ``FVarId) []
  let roomE := mkNatLit room
  let includes ← closureDataIncludes (← Term.exprToSyntax context.program) true context.owned[9]?
  let builtS ← Term.exprToSyntax context.built
  let ready := natReady context after
  match tree with
  | .scalarIf typeName resultType discriminant alternatives arms =>
    let armProofs ← arms.toList.mapM fun (alternative, arm) => do
      return (alternative, ← ready owned borrowed room tagged arm)
    context.casesReady (mkAppN (mkConst ``ClosureCasesReadyOn.scalarIf)
      (parameters ++ #[after, owned, borrowed, roomE, tagged, nilE, typeName, resultType,
        discriminant, alternatives])) 4 armProofs
  | .release objectId check objects next rest =>
    let erased ← mkAppM ``List.erase #[owned, objectId]
    let taggedLocals ← Body.listElements tagged
    let mut kept := #[]
    for taggedLocal in taggedLocals do
      if let some member ← memberProof taggedLocal erased then
        kept := kept.push (taggedLocal, member)
    let forgets := kept.size != taggedLocals.size
    let keptE ← if forgets then mkListLit (mkConst ``FVarId) (kept.map (·.1)).toList
      else pure tagged
    let nextReady ← ready erased nilE room keptE rest
    let terms := #[← `(⟨fun step => step, fun step => step⟩),
      ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
      ← `(($includes).refCount)]
    let memberProofs : Array (Expr → MetaM Expr) :=
      #[fun _ => do
          let some member ← memberProof objectId owned
            | throwError "counted: the released local {objectId} is not owned"
          return member,
        fun type => do Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) kept.toList,
        reflOfEquation]
    let released ← match objects.getAppFnArgs with
      | (``Option.some, #[_, count]) =>
        letReady ``ClosureCasesReadyOn.decrementOwnedKnown parameters
          #[after, owned, borrowed, roomE, keptE, nilE, objectId, check, count, next] terms
          (#[mkDecideProof] ++ memberProofs) nextReady
      | _ =>
        letReady ``ClosureCasesReadyOn.decrementOwned parameters
          #[after, owned, borrowed, roomE, keptE, nilE, objectId, check, next] terms memberProofs
          nextReady
    unless forgets do return released
    let releasedArguments := (← instantiateMVars (← inferType released)).getAppArgs
    let code := releasedArguments[releasedArguments.size - 2]!
    letReady ``ClosureCasesReadyOn.forget parameters
      #[after, owned, borrowed, roomE, tagged, nilE, keptE, code]
      #[]
      #[fun type => do
          let members ← kept.toList.mapM fun (taggedLocal, _) => do
            let some member ← memberProof taggedLocal tagged
              | throwError "counted: the kept local {taggedLocal} is not tagged"
            return (taggedLocal, member)
          Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) members]
      released
  | .natural declaration next literal rest =>
    let nextReady ← ready (← mkAppM ``List.cons #[letFVarId declaration, owned]) borrowed room
      tagged rest
    let some (_, _, builtRight) := (← instantiateMVars (← inferType context.built)).eq?
      | throwError "counted: unexpected build {context.built} of the inline-closure header"
    let header := mkAppN
      (mkConst ``EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build)
      #[mkConst ``EmitC.LP64ClightContext.context, mkApp (mkConst ``List.nil [0]) (mkConst ``String),
        builtRight.appArg!, context.built]
    letReady ``ClosureCasesReadyOn.natural parameters
      #[after, owned, borrowed, roomE, tagged, nilE, declaration, next, literal] #[]
      #[fun headerType => do
          return mkApp2 (mkConst ``Classical.choice [← getLevel headerType]) headerType header,
        fun _ => pure (mkApp (mkConst ``prims_withPartialApply_literalRefinement) context.globals),
        reflOfEquation, mkDecideProof, reflOfEquation, mkDecideProof, mkDecideProof,
        mkDecideProof, mkDecideProof, mkDecideProof] nextReady
  | .natSub declaration next values big =>
    let nextReady ← bigReady context (letFVarId declaration) after owned borrowed room tagged big
    let (profileHeader, base) ← context.profileBase
    let index ← natSubIndex context declaration next
    letReady ``ClosureCasesReadyOn.natSub_of_check parameters
      #[after, owned, borrowed, roomE, tagged, nilE, declaration, next, values, profileHeader,
        base, context.profile, context.module, mkNatLit index] #[]
      #[reflOfEquation, reflOfEquation, reflOfEquation, reflOfEquation,
        kernelTrueEq "the call check of Nat.sub", kernelTrueEq "the freshness check of Nat.sub",
        mkDecideProof] nextReady
  | .leaf code steps tail =>
    let proof ← leafReady context owned borrowed room code steps tail
    return mkAppN (mkConst ``ClosureCasesReadyOn.owned)
      (parameters ++ #[after, owned, borrowed, roomE, tagged, nilE, code, proof,
        ← mkEqRefl (mkConst ``Bool.false)])
  | .objectCases typeName resultType discriminant alternatives arms =>
    let some member ← memberProof discriminant tagged
      | throwError "counted: the discriminant {discriminant} of a cases block is not tagged"
    let armProofs ← arms.toList.mapM fun (alternative, arm) => do
      return (alternative, ← ready owned borrowed room tagged arm)
    context.casesReady (mkAppN (mkConst ``ClosureCasesReadyOn.objectCases)
      (parameters ++ #[after, owned, borrowed, roomE, tagged, nilE, discriminant, typeName,
        resultType, alternatives, member, context.layer])) 3 armProofs
  | .increment objectId count check next rest =>
    let value ← countValue count
    unless value ≤ room do throwError "counted: an increment by {value} at room {room}"
    let nextReady ← ready (← mkAppM ``HAppend.hAppend
      #[← mkAppM ``List.replicate #[count, objectId], owned]) borrowed (room - value) tagged rest
    letReady ``ClosureCasesReadyOn.increment parameters
      #[after, owned, borrowed, mkNatLit (room - value), tagged, nilE, objectId, count, check, next]
      #[← `(($includes).refCount),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $builtS))]
      #[mkDecideProof, sourceProof objectId owned borrowed] nextReady
  | .projection declaration next objectId index rest =>
    let nextReady ← ready owned (← mkAppM ``List.cons #[letFVarId declaration, borrowed]) room
      tagged rest
    letReady ``ClosureCasesReadyOn.projection parameters
      #[after, owned, borrowed, roomE, tagged, nilE, declaration, next, index, objectId]
      #[← `(rfl),
        ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
          $(← Term.exprToSyntax context.certificate) [] $builtS)]
      #[reflOfEquation, reflOfEquation, reflOfEquation,
        fun type => sourceProof objectId owned borrowed type,
        mkDecideProof, mkDecideProof, mkDecideProof, mkDecideProof, reflOfEquation] nextReady
  | .contractLet declaration next function rest =>
    let nextReady ← ready owned borrowed room tagged rest
    let (profileHeader, base) ← context.profileBase
    letReady ``ClosureCasesReadyOn.contractLet_of_check parameters
      #[owned, borrowed, roomE, tagged, nilE, declaration, next, after, profileHeader, base,
        context.profile, context.module] #[]
      #[reflOfEquation, reflOfEquation, kernelTrueEq s!"the call check of {function}",
        kernelTrueEq s!"the freshness check of {function}"] nextReady

end CertiLean.Tactic.Certify.Counted
