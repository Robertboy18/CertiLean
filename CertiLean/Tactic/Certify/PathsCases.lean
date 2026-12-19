/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.OwnedPapPaths
import CertiLean.Tactic.Certify.ClosureSteps

/-!
# Callees whose `cases` blocks on object parameters lie on every path

The counted route of `certilean` (`certifyClosure`, `Tactic/Certify/Counted.lean`) certifies
a callee of an owned call by `ClosureCasesReady` at the locals that it tags. This module reads a
callee whose body is a tree of `cases` blocks on its tagged parameters, the parameters of object
type whose blocks lie on every path of the body (`pathsTagged`, `Closure/OwnedPapPaths.lean`),
each block reached through releases of owned locals only, and builds the proof of that tree:

* `PathsTree` and `pathsTree`: the body read as such a tree, as the kernel's head normal forms
  show: the releases `dec x 1 c false none` before a block, the blocks on tagged locals, and the
  other bodies with their steps (`leafSteps`: `closureApplications` with blocks in arms, or the
  leading releases of a body that applies no closure);
* `pathsTree?`: the tree of a callee when its blocks need the tagged locals of every path: a
  release before its first block, or blocks on two tagged parameters at least;
* `pathsReleasedNames` and `pathsRoom`: the locals that the tree releases or consumes, and the
  largest room of its other bodies;
* `pathsTaggedLocals`, `identityRefinement` and `taggedPathsPremise`: the tagged locals of such a
  callee, the identity refinement of the decrements and the premise `taggedPaths`
  (`taggedPaths_of_pathsTagged`), as `ClosureOwnedBodyReady.papCallNodePaths` asks them, and
  the premise `tags` of `ClosureOwnedBodyReady.papCallNodeTaggedAt` at such a callee
  (`pathsTags`);
* `pathsReady`: the proof of `ClosureCasesReadyWith` of the tree: one
  `ClosureCasesReadyWith.decrementOwned` per release, one `ClosureCasesReadyWith.objectCases` per
  block, and `ClosureCasesReadyWith.owned` of the proof of `ClosureOwnedBodyReady` of each other
  body (`ownedReady`), widened to the room of the tree.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A body read as a tree of `cases` blocks on tagged locals (`pathsTree`): a release
`dec x 1 c false none` before a subtree (`release`: its local, its check, the body after it and
the subtree of that body), a `cases` block on a tagged local (`cases`: its type name, result type,
discriminant and alternatives, with the subtree of the body of each alternative), another body
(`leaf`: the body, its steps and the body after them, as `leafSteps` reads them), or a field
projection `let y := proj[i] x` of a tagged local or of another such projection, whose local is
the discriminant of a block below it (`projection`: the declaration, the body after it, `x`, `i`
and the subtree of that body), or an increment `inc x n c false` of a tagged local or of such a
projection before a subtree (`increment`: its local, its count, its check, the body after it, the
count's value and the subtree of that body). -/
inductive PathsTree where
  | release (objectId check next : Expr) (rest : PathsTree)
  | cases (typeName resultType discriminant alternatives : Expr) (arms : Array (Expr × PathsTree))
  | leaf (code : Expr) (steps : Array ClosureStep) (tail : Expr)
  | projection (declaration next objectId index : Expr) (rest : PathsTree)
  | increment (objectId count check next : Expr) (value : Nat) (rest : PathsTree)

instance : Inhabited PathsTree := ⟨.leaf default #[] default⟩

/-- The steps of a body `code` that is not a block of a tree, and the body after them: its
closure applications and the steps around them with `cases` blocks in the arms of `cases` blocks
(`closureApplications` at `nested`, with the leading releases of the arms of a final block,
`armReleases`), or its leading releases (`releaseStep?`) when it applies no closure. -/
def leafSteps (projections : Bool) (callees : List Name) (code : Expr) :
    MetaM (Array ClosureStep × Expr) := do
  let (steps, tail) ← closureApplications projections callees code (nested := true)
  unless steps.isEmpty do return (← armReleases steps, tail)
  let mut releases := #[]
  let mut rest := code
  repeat
    let some (step, next) ← releaseStep? (← Body.kernelWhnf rest) | break
    releases := releases.push step
    rest := next
  return (releases, rest)

/-- The body `code` as a tree of `cases` blocks on the locals of the names `tagged`: its leading
release `dec x 1 c false none` (`releaseStep?`, with no object count) before a subtree that is
not a leaf, a `cases` block on a local of `tagged` with the trees of its alternatives' bodies, a
field projection `let y := proj[i] x` of a local `x` of `tagged` whose local `y` is named in
`spines` before a subtree that is not a leaf, at the locals of `tagged` and `y`, an increment
`inc x n c false` of a local `x` of `tagged` by a literal `n` of at most `0x10000` before a
subtree that is not a leaf, when `spines` names a local, or a leaf of its steps (`leafSteps`). -/
partial def pathsTree (projections : Bool) (callees : List Name) (tagged : Array Name)
    (code : Expr) (spines : Array Name := #[]) : MetaM PathsTree := do
  let head ← Body.kernelWhnf code
  if let some (.decrement objectId check objects next, _) := (← releaseStep? head) then
    if (← Body.kernelWhnf objects).isAppOf ``Option.none then
      let rest ← pathsTree projections callees tagged next spines
      unless rest matches .leaf .. do return .release objectId check next rest
  if let (``Code.let, #[_, declaration, next]) := head.getAppFnArgs then
    let impure := mkConst ``Purity.impure
    unless spines.isEmpty do
      if let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name)
          (mkApp2 (mkConst ``LetDecl.fvarId) impure declaration)) then
        if spines.contains name then
          let value ← Body.kernelWhnf (mkApp2 (mkConst ``LetDecl.value) impure declaration)
          if let (``LetValue.oproj, #[_, index, objectId, _]) := value.getAppFnArgs then
            let source ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
            if source.any tagged.contains then
              let rest ← pathsTree projections callees (tagged.push name) next spines
              unless rest matches .leaf .. do
                return .projection declaration next objectId (← Body.kernelWhnf index) rest
  if let (``Code.inc, #[_, objectId, count, check, persistent, next, _]) := head.getAppFnArgs then
    unless spines.isEmpty do
      let name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
      if let .lit (.natVal value) ← Body.kernelWhnf count then
        if name.any tagged.contains && value ≤ 0x10000 &&
            (← Body.kernelWhnf persistent).isConstOf ``Bool.false then
          let rest ← pathsTree projections callees tagged next spines
          unless rest matches .leaf .. do return .increment objectId count check next value rest
  if let (``Code.cases, #[_, cases]) := head.getAppFnArgs then
    if let #[_, typeName, resultType, discriminant, alternativesArray] :=
        (← Body.kernelWhnf cases).getAppArgs then
      let name ← Body.decodeName (mkApp (mkConst ``FVarId.name) discriminant)
      if name.any tagged.contains then
        let alternatives ← mkAppM ``Array.toList #[alternativesArray]
        let mut arms := #[]
        for alternative in ← Body.listElements alternatives do
          let arm ← pathsTree projections callees tagged (← mkAppM ``Alt.getCode #[alternative])
            spines
          arms := arms.push (alternative, arm)
        return .cases typeName resultType discriminant alternatives arms
  let (steps, tail) ← leafSteps projections callees code
  return .leaf code steps tail

/-- Whether the step `step` calls a callee or partially applies (`ClosureStep.call`,
`ClosureStep.pap`), itself or in the arms of its `cases` block. -/
partial def ClosureStep.callsOrPaps : ClosureStep → Bool
  | .call .. | .pap .. => true
  | .branch _ _ _ _ arms => arms.any fun arm => arm.2.2.1.any ClosureStep.callsOrPaps
  | _ => false

/-- The steps of the leaves of the tree `tree`, in order. -/
partial def PathsTree.leaves : PathsTree → Array (Array ClosureStep)
  | .release _ _ _ rest => rest.leaves
  | .cases _ _ _ _ arms => arms.foldl (fun leaves (_, arm) => leaves ++ arm.leaves) #[]
  | .leaf _ steps _ => #[steps]
  | .projection _ _ _ _ rest | .increment _ _ _ _ _ rest => rest.leaves

/-- The projections of the tree `tree`, in order: of each, the local that it binds, the local
that it projects from and the position of the field. -/
partial def PathsTree.projections : PathsTree → Array (Expr × Expr × Expr)
  | .release _ _ _ rest => rest.projections
  | .cases _ _ _ _ arms => arms.foldl (fun found (_, arm) => found ++ arm.projections) #[]
  | .leaf .. => #[]
  | .projection declaration _ objectId index rest =>
    #[(mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration, objectId, index)] ++
      rest.projections
  | .increment _ _ _ _ _ rest => rest.projections

/-- The tree (`pathsTree`) of the body `code` of the declaration `declaration` and the names of
its tagged parameters, those that `pathsTagged code` selects (by the kernel), when its blocks need
the tagged locals of every path: a release before its first block, or blocks on two tagged
parameters at least, and no leaf calls a callee or partially applies
(`ClosureStep.callsOrPaps`); `none` otherwise. -/
def pathsTree? (projections : Bool) (callees : List Name) (declaration code : Expr) :
    MetaM (Option (PathsTree × Array Name)) := do
  let params ← mkAppM ``Array.toList
    #[← mkAppM ``Signature.params #[← mkAppM ``Decl.toSignature #[declaration]]]
  let taggedE ← mkAppM ``List.filter #[mkApp (mkConst ``pathsTagged) code, params]
  let mut tagged := #[]
  for parameter in ← Body.listElements taggedE do
    let some name ← Body.decodeName
        (mkApp (mkConst ``FVarId.name) (← mkAppM ``Param.fvarId #[parameter]))
      | return none
    tagged := tagged.push name
  let tree ← pathsTree projections callees tagged code
  if tree.leaves.any (·.any ClosureStep.callsOrPaps) then return none
  match tree with
  | .release .. => return some (tree, tagged)
  | .cases .. => return if 2 ≤ tagged.size then some (tree, tagged) else none
  | .leaf .. | .projection .. | .increment .. => return none

/-- The locals that the tree `tree` releases or that the closure applications of the owned heads
of its leaves consume (`headReleased`, `headConsumed`), in order. -/
partial def pathsLocals : PathsTree → MetaM (Array Expr)
  | .release objectId _ _ rest => return #[objectId] ++ (← pathsLocals rest)
  | .cases _ _ _ _ arms => arms.foldlM (init := #[]) fun locals (_, arm) =>
    return locals ++ (← pathsLocals arm)
  | .leaf _ steps _ => do
    let head := ownedPrefix steps
    return headReleased head ++ (← headConsumed head)
  | .projection _ _ _ _ rest | .increment _ _ _ _ _ rest => pathsLocals rest

/-- The names of the tagged locals `tagged` of the tree `tree`, then those of the locals that it
releases or consumes (`pathsLocals`), each once: the parameters that its callee owns. -/
def pathsReleasedNames (tagged : Array Name) (tree : PathsTree) : MetaM (Array Name) := do
  (← pathsLocals tree).foldlM (init := tagged) fun names objectId => do
    let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
      | throwError "counted: a release of {objectId} in a tree of cases blocks"
    return if names.contains name then names else names.push name

/-- The room of the tree `tree`: the largest room of the owned heads of its leaves
(`ownedRoom`), each after the counts of the increments on its path. -/
partial def pathsRoom : PathsTree → MetaM Nat
  | .release _ _ _ rest => pathsRoom rest
  | .cases _ _ _ _ arms => arms.foldlM (init := 0) fun room (_, arm) =>
    return max room (← pathsRoom arm)
  | .leaf _ steps _ => ownedRoom (ownedPrefix steps)
  | .projection _ _ _ _ rest => pathsRoom rest
  | .increment _ _ _ _ value rest => return value + (← pathsRoom rest)

/-- The locals of the parameters of the declaration of the callee `callee` that its body `code`
inspects on every path (`pathsTagged`), as a term. -/
def pathsTaggedLocals (callee code : Expr) : TermElabM Expr := do
  let calleeS ← Term.exprToSyntax callee
  let codeS ← Term.exprToSyntax code
  let tagged ← Term.elabTerm (← `(((($calleeS).declaration.params.toList.filter
    (CertiLean.CompCert.V318.Concrete.Runtime.pathsTagged $codeS)).map
      Lean.Compiler.LCNF.Param.fvarId))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars tagged

/-- The premise `decrementRefinement : DecrementRefinement primitives` of type `type`, by the
identity on both steps. -/
def identityRefinement (type : Expr) : TermElabM Expr := do
  let proof ← Term.elabTermEnsuringType (← `(⟨fun step => step, fun step => step⟩)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars proof

/-- The premise `taggedPaths` of `ClosureOwnedBodyReady.papCallNodePaths` of type `type` at the
body `code` of the callee, by `taggedPaths_of_pathsTagged` at the parameter list of the premise's
membership. -/
def taggedPathsPremise (code type : Expr) : TermElabM Expr := do
  let .forallE _ _ (.forallE _ membership _ _) _ := type
    | throwError "counted: unexpected premise {type}"
  return mkApp2 (mkConst ``taggedPaths_of_pathsTagged) code membership.appFn!.appArg!

/-- The premise `tags` of `ClosureOwnedBodyReady.papCallNodeTaggedAt` of type `type` at the
generated callee `target` whose body `code` is a tree of `cases` blocks:
`CasesOnPathsWith.keptFacts_of_closedCall` at `PathsFact.constructors`, the tagged parameters
`pathsTagged code`, the body by `GeneratedCallee.value`, the identity refinement of the
decrements, the membership of the callee by `member`, the distinct names by `decide`, the
absence of a primitive by `notPrimitive` and `taggedPathsPremise`. -/
def pathsTags (member notPrimitive : Expr → TermElabM Expr) (target code type : Expr) :
    TermElabM Expr :=
  forallBoundedTelescope type (some 7) fun binders _ => do
    let facts := mkConst ``CasesOnPathsWith.keptFacts_of_closedCall
    let (values, _, _) ← forallMetaBoundedTelescope (← inferType facts) 22
    unless values.size == 22 && binders.size == 7 do
      throwError "counted: unexpected statement of {facts}"
    for (value, binder) in (values.extract 15 22).zip binders do
      unless ← isDefEq value binder do
        throwError "counted: the run premise {← inferType binder} of {facts}"
    unless ← isDefEq values[4]! (mkConst ``PathsFact.constructors) do
      throwError "counted: the facts of {facts}"
    values[10]!.mvarId!.assign code
    values[13]!.mvarId!.assign (mkApp (mkConst ``pathsTagged) code)
    values[11]!.mvarId!.assign (← mkAppM ``GeneratedCallee.value #[target])
    let premise (index : Nat) (proof : Expr → TermElabM Expr) : TermElabM Unit := do
      values[index]!.mvarId!.assign (← proof (← instantiateMVars (← inferType values[index]!)))
    premise 1 identityRefinement
    premise 7 member
    premise 8 (fun type => mkDecideProof type)
    premise 9 (fun type => mkDecideProof type)
    premise 12 notPrimitive
    premise 14 (taggedPathsPremise code)
    mkLambdaFVars binders (← instantiateMVars (mkAppN facts values))

/-- The object-tag layer `ObjectTagLayer.header` of the program `program` and the runtime
`runtime` at the inline-closure header of the certificate `certificate`, whose build `built`
proves, with the data runtime layers of `closureDataIncludes` at `runtime` (lifted across the
contract layer and, with `Nat` arithmetic, across its layer too). -/
def objectTagLayer (program runtime certificate built : Expr) : TermElabM Expr := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) true (some runtime)
  let layer ← Term.elabTermEnsuringType
    (← `(CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagLayer.header
      $(← Term.exprToSyntax certificate) [] $(← Term.exprToSyntax built) ($includes).isScalar))
    (mkApp2 (mkConst ``ObjectTagLayer) program runtime)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars layer

/-- The positions of the first pair of the local `element` in the list `spines` of pairs of a
local and a list of positions, and a proof that this pair is in `spines` (`List.Mem`, by its
constructors), when the kernel reduces `spines` to a list with such a pair; `none` otherwise. -/
def spineMember (element spines : Expr) : MetaM (Option (Expr × Expr)) := do
  let pairType ← mkAppM ``Prod #[mkConst ``FVarId, ← mkAppM ``List #[mkConst ``Nat]]
  let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) element) | return none
  let mut before : Array Expr := #[]
  let mut list := spines
  repeat
    let (``List.cons, #[_, head, tail]) := (← Body.kernelWhnf list).getAppFnArgs | return none
    let (``Prod.mk, #[_, _, entry, indices]) := (← Body.kernelWhnf head).getAppFnArgs
      | return none
    if (← Body.decodeName (mkApp (mkConst ``FVarId.name) entry)) == some name then
      let mut proof := mkApp3 (mkConst ``List.Mem.head [0]) pairType head tail
      let mut rest := mkApp3 (mkConst ``List.cons [0]) pairType head tail
      for earlier in before.reverse do
        proof := mkApp5 (mkConst ``List.Mem.tail [0]) pairType head earlier rest proof
        rest := mkApp3 (mkConst ``List.cons [0]) pairType earlier rest
      return some (indices, proof)
    before := before.push head
    list := tail
  return none

/-- Extract the released code before forgetting tags. Both the final relation and
the constructor-exit mode follow the code in a closure cases certificate. -/
def releasedCode (proof : Expr) : MetaM Expr := do
  let type ← instantiateMVars (← inferType proof)
  unless type.isAppOfArity ``ClosureCasesReadyOn 29 do
    throwError "counted: unexpected release certificate {type}"
  return type.getAppArgs[26]!

/-- The proof of `ClosureCasesReadyWith` at the parameters `parameters` (those of
`ClosureOwnedBodyReady`) and `applies = false`, or with `spines? = some spines` of
`ClosureCasesReadyOn` at `applies = false`, no kinded local, no self tail call and the spines
`spines`, from the owned locals `owned` and the borrowed locals `borrowed`, at the room `room`,
the tagged locals `tagged` and no shared local, of the tree `tree` (`pathsTree`) in the program
`program` at the inline-closure header of the certificate `certificate`, whose build `built`
proves, at the object-tag layer `layer` (`objectTagLayer`):

* a release is `decrementOwned` at the decrement declarations of the header
  (`EndToEnd.inlineDecrementHeader`), its local owned and every tagged local owned after it by
  `memberProof`; with spines, the tagged locals not owned after it are dropped first
  (`ClosureCasesReadyOn.forget`, the others tagged by `memberProof`), and the subtree is read at
  the others;
* an increment by `n` is `ClosureCasesReadyOn.increment` at the reference-count layer of the
  runtime and the ownership header (`EndToEnd.inlineOwnershipHeader`), the count by `decide`, its
  local owned or borrowed by `sourceProof`, and the subtree at `n` more copies of its local owned
  and the room less `n`;
* a block is `objectCases` (`casesReady`, with its `3` premises), its discriminant tagged by
  `memberProof`, or else `ClosureCasesReadyOn.objectCasesSpine`, its discriminant and the
  positions that `spines` lists first for it (`spineMember`) among `spines`, and borrowed by
  `sourceProof`;
* a projection is `ClosureCasesReadyOn.projection` at the generated-main projection identifiers,
  the transparent helpers of the header, the equations by `rfl`, its source owned or borrowed by
  `sourceProof`, its local fresh by `decide` and `spinesProjected` by `rfl`;
* a leaf is `owned` of `ClosureOwnedBodyReady.closure` of `stepsReady` of its steps when its
  owned head (`ownedPrefix`) is empty, of `ownedReady` of its owned head (at the arities
  `globals`, the premise `keeps?`, `stepsReady` of the rest, `armReady` and `branchReady`)
  otherwise, widened to `room` (`ClosureOwnedBodyReady.widen`).

Each constructor is the one of `ClosureCasesReadyWith` at `spines? = none` and of
`ClosureCasesReadyOn` otherwise, where `owned` also takes `rfl` of `false = false` and every
constructor takes the default last index (`afterDefault`). -/
partial def pathsReady (parameters : Array Expr) (program certificate built globals : Expr)
    (keeps? : Option Expr) (tagged : Expr) (room : Nat) (layer : Expr)
    (casesReady : Expr → Nat → List (Expr × Expr) → TermElabM Expr)
    (stepsReady armReady : Array ClosureStep → Expr → TermElabM Expr)
    (branchReady : Array Expr → Expr → Expr → Expr → Expr → List (Expr × Expr) → TermElabM Expr)
    (owned borrowed : Expr) (tree : PathsTree) (spines? : Option Expr := none) :
    TermElabM Expr := do
  let nilE ← mkListLit (mkConst ``FVarId) []
  let (casesParameters, family) ← match spines? with
    | some spines => do
      let noContracts := mkLambda `_ .default (mkConst ``Name)
        (mkApp (mkConst ``Option.none [0]) (mkConst ``Clight.Function))
      pure (parameters ++ #[mkConst ``Bool.false, nilE, mkConst ``Bool.false, spines,
        noContracts, mkConst ``Bool.false, ← afterDefault ``ClosureCasesReadyOn 1], ``ClosureCasesReadyOn)
    | none => pure (parameters.push (mkConst ``Bool.false), ``ClosureCasesReadyWith)
  let untailed := if spines?.isSome then
      #[mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)]
    else #[]
  let roomE := mkNatLit room
  let ready (owned borrowed : Expr) (room : Nat) (tagged : Expr) (tree : PathsTree) :=
    pathsReady parameters program certificate built globals keeps? tagged room layer casesReady
      stepsReady armReady branchReady owned borrowed tree spines?
  let includes ← closureDataIncludes (← Term.exprToSyntax program) true
  let builtS ← Term.exprToSyntax built
  match tree with
  | .release objectId check next rest =>
    let after ← mkAppM ``List.erase #[owned, objectId]
    let taggedLocals ← Body.listElements tagged
    let mut kept := #[]
    for taggedLocal in taggedLocals do
      if let some member ← memberProof taggedLocal after then
        kept := kept.push (taggedLocal, member)
      else if spines?.isNone then
        throwError "counted: the tagged local {taggedLocal} is not owned after the release of \
          {objectId}"
    let forgets := kept.size != taggedLocals.size
    let keptE ← if forgets then mkListLit (mkConst ``FVarId) (kept.map (·.1)).toList
      else pure tagged
    let nextReady ← ready after nilE room keptE rest
    let released ← letReady (family ++ `decrementOwned) casesParameters
      #[owned, borrowed, roomE, keptE, nilE, objectId, check, next]
      #[← `(⟨fun step => step, fun step => step⟩),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
        ← `(($includes).refCount)]
      #[fun _ => do
          let some member ← memberProof objectId owned
            | throwError "counted: the released local {objectId} is not owned"
          return member,
        fun type => do Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) kept.toList,
        reflOfEquation] nextReady
    unless forgets do return released
    let code ← releasedCode released
    letReady ``ClosureCasesReadyOn.forget casesParameters
      #[owned, borrowed, roomE, tagged, nilE, keptE, code]
      #[]
      #[fun type => do
          let members ← kept.toList.mapM fun (taggedLocal, _) => do
            let some member ← memberProof taggedLocal tagged
              | throwError "counted: the kept local {taggedLocal} is not tagged"
            return (taggedLocal, member)
          Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) members]
      released
  | .cases typeName resultType discriminant alternatives arms =>
    let armProofs ← arms.toList.mapM fun (alternative, arm) => do
      return (alternative, ← ready owned borrowed room tagged arm)
    if let some member ← memberProof discriminant tagged then
      return ← casesReady (mkAppN (mkConst (family ++ `objectCases))
        (casesParameters ++ #[owned, borrowed, roomE, tagged, nilE, discriminant, typeName,
          resultType, alternatives, member, layer])) 3 armProofs
    let some spines := spines?
      | throwError "counted: the discriminant {discriminant} of a cases block is not tagged"
    let some (indices, member) ← spineMember discriminant spines
      | throwError "counted: the discriminant {discriminant} of a cases block has no spine"
    let block := mkAppN (mkConst ``ClosureCasesReadyOn.objectCasesSpine)
      (casesParameters ++ #[owned, borrowed, roomE, tagged, nilE, discriminant, indices, typeName,
        resultType, alternatives, member])
    let .forallE _ liveType _ _ ← whnf (← inferType block)
      | throwError "counted: unexpected statement of {block}"
    let live ← sourceProof discriminant owned borrowed liveType
    casesReady (mkAppN block #[live, layer]) 3 armProofs
  | .projection declaration next objectId index rest =>
    let fvarId := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
    let nextReady ← ready owned (← mkAppM ``List.cons #[fvarId, borrowed]) room tagged rest
    letReady ``ClosureCasesReadyOn.projection casesParameters
      #[owned, borrowed, roomE, tagged, nilE, declaration, next, index, objectId]
      #[← `(rfl),
        ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
          $(← Term.exprToSyntax certificate) [] $builtS)]
      #[reflOfEquation, reflOfEquation, reflOfEquation,
        fun type => sourceProof objectId owned borrowed type,
        mkDecideProof, mkDecideProof, mkDecideProof, mkDecideProof, reflOfEquation] nextReady
  | .increment objectId count check next value rest =>
    unless spines?.isSome do
      throwError "counted: an increment of {objectId} in a tree of cases blocks with no spine"
    unless value ≤ room do throwError "counted: an increment by {value} at room {room}"
    let nextReady ← ready (← mkAppM ``HAppend.hAppend
      #[← mkAppM ``List.replicate #[count, objectId], owned]) borrowed (room - value) tagged rest
    letReady ``ClosureCasesReadyOn.increment casesParameters
      #[owned, borrowed, mkNatLit (room - value), tagged, nilE, objectId, count, check, next]
      #[← `(($includes).refCount),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $builtS))]
      #[mkDecideProof, sourceProof objectId owned borrowed] nextReady
  | .leaf code steps tail =>
    let head := ownedPrefix steps
    let rest := stepsReady (steps.extract head.size steps.size) tail
    let (proof, leafRoom) ←
      if head.isEmpty then do
        pure (← ownedClosureReady parameters owned borrowed code (← rest), 0)
      else
        ownedReady parameters program certificate built owned borrowed globals keeps? head rest
          armReady branchReady
    let proof ← if leafRoom == room then pure proof else do
      let fit ← mkDecideProof (← mkLe (mkNatLit leafRoom) roomE)
      pure (mkAppN (mkConst ``ClosureOwnedBodyReady.widen)
        (parameters ++ #[← ownedAfterDefault, ← ownedNatsDefault, owned, borrowed,
          mkNatLit leafRoom, roomE, code, fit, proof]))
    return mkAppN (mkConst (family ++ `owned))
      (casesParameters ++ #[owned, borrowed, roomE, tagged, nilE, code, proof] ++ untailed)

end CertiLean.Tactic.Certify.Counted
