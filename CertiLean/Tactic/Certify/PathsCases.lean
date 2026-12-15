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
  (`taggedPaths_of_pathsTagged`), as `ClosureOwnedBodyReady.papCallNodePaths` asks them;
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
discriminant and alternatives, with the subtree of the body of each alternative), or another body
(`leaf`: the body, its steps and the body after them, as `leafSteps` reads them). -/
inductive PathsTree where
  | release (objectId check next : Expr) (rest : PathsTree)
  | cases (typeName resultType discriminant alternatives : Expr) (arms : Array (Expr × PathsTree))
  | leaf (code : Expr) (steps : Array ClosureStep) (tail : Expr)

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
not a leaf, a `cases` block on a local of `tagged` with the trees of its alternatives' bodies, or
a leaf of its steps (`leafSteps`). -/
partial def pathsTree (projections : Bool) (callees : List Name) (tagged : Array Name)
    (code : Expr) : MetaM PathsTree := do
  let head ← Body.kernelWhnf code
  if let some (.decrement objectId check objects next, _) := (← releaseStep? head) then
    if (← Body.kernelWhnf objects).isAppOf ``Option.none then
      let rest ← pathsTree projections callees tagged next
      unless rest matches .leaf .. do return .release objectId check next rest
  if let (``Code.cases, #[_, cases]) := head.getAppFnArgs then
    if let #[_, typeName, resultType, discriminant, alternativesArray] :=
        (← Body.kernelWhnf cases).getAppArgs then
      let name ← Body.decodeName (mkApp (mkConst ``FVarId.name) discriminant)
      if name.any tagged.contains then
        let alternatives ← mkAppM ``Array.toList #[alternativesArray]
        let mut arms := #[]
        for alternative in ← Body.listElements alternatives do
          let arm ← pathsTree projections callees tagged (← mkAppM ``Alt.getCode #[alternative])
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
  | .leaf .. => return none

/-- The locals that the tree `tree` releases or that the closure applications of the owned heads
of its leaves consume (`headReleased`, `headConsumed`), in order. -/
partial def pathsLocals : PathsTree → MetaM (Array Expr)
  | .release objectId _ _ rest => return #[objectId] ++ (← pathsLocals rest)
  | .cases _ _ _ _ arms => arms.foldlM (init := #[]) fun locals (_, arm) =>
    return locals ++ (← pathsLocals arm)
  | .leaf _ steps _ => do
    let head := ownedPrefix steps
    return headReleased head ++ (← headConsumed head)

/-- The names of the tagged locals `tagged` of the tree `tree`, then those of the locals that it
releases or consumes (`pathsLocals`), each once: the parameters that its callee owns. -/
def pathsReleasedNames (tagged : Array Name) (tree : PathsTree) : MetaM (Array Name) := do
  (← pathsLocals tree).foldlM (init := tagged) fun names objectId => do
    let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) objectId)
      | throwError "counted: a release of {objectId} in a tree of cases blocks"
    return if names.contains name then names else names.push name

/-- The room of the tree `tree`: the largest room of the owned heads of its leaves
(`ownedRoom`). -/
partial def pathsRoom : PathsTree → MetaM Nat
  | .release _ _ _ rest => pathsRoom rest
  | .cases _ _ _ _ arms => arms.foldlM (init := 0) fun room (_, arm) =>
    return max room (← pathsRoom arm)
  | .leaf _ steps _ => ownedRoom (ownedPrefix steps)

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

/-- The object-tag layer `ObjectTagLayer.header` of the program `program` and the runtime
`runtime` at the inline-closure header of the certificate `certificate`, whose build `built`
proves. -/
def objectTagLayer (program runtime certificate built : Expr) : TermElabM Expr := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) true
  let layer ← Term.elabTermEnsuringType
    (← `(CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagLayer.header
      $(← Term.exprToSyntax certificate) [] $(← Term.exprToSyntax built) ($includes).isScalar))
    (mkApp2 (mkConst ``ObjectTagLayer) program runtime)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars layer

/-- The proof of `ClosureCasesReadyWith` at the parameters `parameters` (those of
`ClosureOwnedBodyReady`) and `applies = false`, from the owned locals `owned` and the borrowed
locals `borrowed`, at the room `room`, the tagged locals `tagged` and no shared local, of the
tree `tree` (`pathsTree`) in the program `program` at the inline-closure header of the
certificate `certificate`, whose build `built` proves, at the object-tag layer `layer`
(`objectTagLayer`):

* a release is `ClosureCasesReadyWith.decrementOwned` at the decrement declarations of the header
  (`EndToEnd.inlineDecrementHeader`), its local owned and every tagged local owned after it by
  `memberProof`;
* a block is `ClosureCasesReadyWith.objectCases` (`casesReady`, with its `3` premises), its
  discriminant tagged by `memberProof`;
* a leaf is `ClosureCasesReadyWith.owned` of `ClosureOwnedBodyReady.closure` of `stepsReady` of
  its steps when its owned head (`ownedPrefix`) is empty, of `ownedReady` of its owned head (at
  the arities `globals`, the premise `keeps?`, `stepsReady` of the rest, `armReady` and
  `branchReady`) otherwise, widened to `room` (`ClosureOwnedBodyReady.widen`). -/
partial def pathsReady (parameters : Array Expr) (program certificate built globals : Expr)
    (keeps? : Option Expr) (tagged : Expr) (room : Nat) (layer : Expr)
    (casesReady : Expr → Nat → List (Expr × Expr) → TermElabM Expr)
    (stepsReady armReady : Array ClosureStep → Expr → TermElabM Expr)
    (branchReady : Array Expr → Expr → Expr → Expr → Expr → List (Expr × Expr) → TermElabM Expr)
    (owned borrowed : Expr) (tree : PathsTree) : TermElabM Expr := do
  let nilE ← mkListLit (mkConst ``FVarId) []
  let casesParameters := parameters.push (mkConst ``Bool.false)
  let roomE := mkNatLit room
  let ready := pathsReady parameters program certificate built globals keeps? tagged room layer
    casesReady stepsReady armReady branchReady
  match tree with
  | .release objectId check next rest =>
    let after ← mkAppM ``List.erase #[owned, objectId]
    let nextReady ← ready after nilE rest
    let includes ← closureDataIncludes (← Term.exprToSyntax program) true
    let builtS ← Term.exprToSyntax built
    let taggedLocals ← Body.listElements tagged
    letReady ``ClosureCasesReadyWith.decrementOwned casesParameters
      #[owned, borrowed, roomE, tagged, nilE, objectId, check, next]
      #[← `(⟨fun step => step, fun step => step⟩),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
        ← `(($includes).refCount)]
      #[fun _ => do
          let some member ← memberProof objectId owned
            | throwError "counted: the released local {objectId} is not owned"
          return member,
        fun type => do
          let members ← taggedLocals.toList.mapM fun taggedLocal => do
            let some member ← memberProof taggedLocal after
              | throwError "counted: the tagged local {taggedLocal} is not owned after the release \
                  of {objectId}"
            return (taggedLocal, member)
          Module.forallMem (mkConst ``FVarId) (← Module.memPredicate type) members,
        reflOfEquation] nextReady
  | .cases typeName resultType discriminant alternatives arms =>
    let some member ← memberProof discriminant tagged
      | throwError "counted: the discriminant {discriminant} of a cases block is not tagged"
    let armProofs ← arms.toList.mapM fun (alternative, arm) => do
      return (alternative, ← ready owned borrowed arm)
    casesReady (mkAppN (mkConst ``ClosureCasesReadyWith.objectCases)
      (casesParameters ++ #[owned, borrowed, roomE, tagged, nilE, discriminant, typeName,
        resultType, alternatives, member, layer])) 3 armProofs
  | .leaf code steps tail =>
    let head := ownedPrefix steps
    let rest := stepsReady (steps.extract head.size steps.size) tail
    let (proof, leafRoom) ←
      if head.isEmpty then do
        let restProof ← rest
        pure (mkAppN (mkConst ``ClosureOwnedBodyReady.closure)
          (parameters ++ #[← ownedAfterDefault, owned, borrowed, mkNatLit 0, code, restProof]),
          0)
      else
        ownedReady parameters program certificate built owned borrowed globals keeps? head rest
          armReady branchReady
    let proof ← if leafRoom == room then pure proof else do
      let fit ← mkDecideProof (← mkLe (mkNatLit leafRoom) roomE)
      pure (mkAppN (mkConst ``ClosureOwnedBodyReady.widen)
        (parameters ++ #[← ownedAfterDefault, owned, borrowed, mkNatLit leafRoom, roomE, code,
          fit, proof]))
    return mkAppN (mkConst ``ClosureCasesReadyWith.owned)
      (casesParameters ++ #[owned, borrowed, roomE, tagged, nilE, code, proof])

end CertiLean.Tactic.Certify.Counted
