/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.ClosureSteps

/-!
# A closure application whose result a `cases` block reads

The counted route of `certilean` (`certifyClosure`, `Tactic/Certify/Counted.lean`) certifies
a body at the inline-closure header that starts with a closure application of its parameters
whose result is the discriminant of the `cases` block right after it,
`let y := f y₁ … yₙ; cases y …`, by `ClosureCasesReadyWith.applyCases` at `applies := true`
(`Closure/ObjTag.lean`): the application consumes the closure and its arguments, the block reads
the tag of the result object (`lean_obj_tag`), and each arm starts with `y` among its owned
locals. The head may start with field projections, nonpersistent increments and releases, one
`ClosureCasesReadyWith.projection`, `increment` or `decrementOwned` each: an increment adds copies
of the local to the owned locals that the application and the arms consume, so the closure may
be a field of a parameter (`let f := proj[i] x; inc f; dec x; let y := f y₁ … yₙ`, as a method of
an instance is read and applied). An arm may start with field projections, increments and
releases and then such an application and block in turn (a `match` on a closure application in
an arm of another), one `ClosureCasesReadyWith.projection`, `increment` or `decrementOwned` per
step and `ClosureCasesReadyWith.applyCases` again, at any depth. This module reads that head and
builds the proof:

* `armReleaseHead`: the field projections, increments and releases at the head of an arm, up to
  its last release, which `ownedReady` reads on the owned locals of the arm;
* `applyCasesHead?`: the application step and the `cases` block on its result, as
  `ClosureStep.branch` with the heads of its arms;
* `withApplyCases`: the premises `ApplicationsKeepUnreached` and `ApplicationsReturnConstructors`
  of the matched applications of a call relation, as locals;
* `nestedApplyCases?` and `applyCasesRoom`: an arm whose body after its head is such a body in
  turn, and the room of the arms;
* `casesStepsReady`: the proof of a body from its field projections, increments and releases on,
  one `ClosureCasesReadyWith.projection`, `increment` or `decrementOwned` each;
* `applyCasesReady`: the proof of `ClosureCasesReadyWith … true` of such a body, whose arms of the
  nested kind are `casesStepsReady` of their head and `applyCasesReady` of the block after it;
* `leadingSteps`: the projections, increments, releases and closure applications in front of the
  application.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The field projections `let y := x.i` with an object-represented destination, the
nonpersistent increments `inc x n c false` with `n ≤ LEAN_RC_INC_MAX` and the releases
`dec x 1 c false` (`releaseStep?`) at the head of the body `code` of an arm, as the kernel's head
normal forms show, as steps up to the last release (`steps` before them; `head` the steps and body
after the last release before them), and the body after that release; no step and `code` itself
when the arm releases nothing there. -/
partial def armReleaseHead (code : Expr) (steps : Array ClosureStep := #[])
    (head : Array ClosureStep × Expr := (#[], code)) : MetaM (Array ClosureStep × Expr) := do
  let whnfCode ← Body.kernelWhnf code
  match whnfCode.getAppFnArgs with
  | (``Code.inc, #[_, objectId, count, check, persistent, next, _]) =>
    let .lit (.natVal value) ← Body.kernelWhnf count | return head
    unless value ≤ 0x10000 && (← Body.kernelWhnf persistent).isConstOf ``Bool.false do
      return head
    armReleaseHead next (steps.push (.increment objectId count check next)) head
  | (``Code.dec, _) =>
    let some (step, next) ← releaseStep? whnfCode | return head
    let steps := steps.push step
    armReleaseHead next steps (steps, next)
  | (``Code.let, #[_, declaration, next]) =>
    let value ← Body.kernelWhnf
      (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
    unless value.isAppOf ``LetValue.oproj && (← Body.kernelTrue
        (mkApp (mkConst ``EmitC.Direct.isObjectType)
          (mkApp2 (mkConst ``LetDecl.type) (mkConst ``Purity.impure) declaration))) do
      return head
    armReleaseHead next (steps.push (.projection declaration next)) head
  | _ => return head

/-- The closure applications at the head of the body `code` of an arm after its releases, with
the steps before them that `ClosureBodyReady` reads (`closureApplications`), and the body after
them, and a last `cases` block after them when one of its arms releases
(`ClosureStep.releases`); no step when another step releases, branches, calls or partially
applies. -/
def armApplications (code : Expr) : MetaM (Array ClosureStep × Expr) := do
  let (steps, tail) ← closureApplications true [] code
  let before := if steps.back?.any (fun step => step matches .branch .. && step.releases) then
    steps.pop else steps
  if before.any fun | .decrement .. | .branch .. | .call .. | .pap .. => true | _ => false then
    return (#[], code)
  return (steps, tail)

/-- The head `let y := f y₁ … yₙ; cases y …` of a body whose steps (`closureApplications`) are the
one application `applications`, or that application and the branch of an arm that applies a
closure: that step and the `cases` block right after it, whose discriminant is the name of `y`, as
`ClosureStep.branch` whose arms read their leading projections, increments and releases
(`armReleaseHead`) and then the closure applications after them (`armApplications`); `none` for
other bodies. -/
def applyCasesHead? (applications : Array ClosureStep) :
    MetaM (Option (ClosureStep × ClosureStep)) := do
  let application ← match applications with
    | #[application] | #[application, .branch ..] => pure application
    | _ => return none
  let .apply declaration next _ _ _ := application | return none
  let (``Code.cases, #[_, cases]) := (← Body.kernelWhnf next).getAppFnArgs | return none
  let #[_, typeName, resultType, discriminant, alternativesArray] :=
      (← Body.kernelWhnf cases).getAppArgs
    | return none
  let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
  let some name ← Body.decodeName (mkApp (mkConst ``FVarId.name) discriminant) | return none
  unless (← Body.decodeName (mkApp (mkConst ``FVarId.name) result)) == some name do return none
  let alternatives ← mkAppM ``Array.toList #[alternativesArray]
  let mut arms := #[]
  for alternative in ← Body.listElements alternatives do
    let armCode ← mkAppM ``Alt.getCode #[alternative]
    let (armSteps, armTail) ← armReleaseHead armCode
    let (applied, appliedTail) ← armApplications armTail
    arms := arms.push (alternative, armCode, armSteps ++ applied, appliedTail)
  return some (application, .branch typeName resultType discriminant alternatives arms)

/-- Runs `k` with the locals `keepsUnreached : ApplicationsKeepUnreached (MatchedApplyClosure
call)` and `returnsConstructors : ApplicationsReturnConstructors (MatchedApplyClosure call)` when
`needed`, the premises of `ClosureCasesReadyWith.applyCases` on the matched applications of the
call relation `call`, and with none otherwise. -/
def withApplyCases {α : Type} (needed : Bool) (call : Expr) (k : Array Expr → TermElabM α) :
    TermElabM α := do
  unless needed do return ← k #[]
  let applications := mkApp (mkConst ``MatchedApplyClosure) call
  withLocalDeclD `keepsUnreached (mkApp (mkConst ``ApplicationsKeepUnreached) applications)
    fun keepsUnreached =>
      withLocalDeclD `returnsConstructors
        (mkApp (mkConst ``ApplicationsReturnConstructors) applications) fun returnsConstructors =>
          k #[keepsUnreached, returnsConstructors]

/-- Whether the step `step` is a field projection, an increment or a release. -/
def ClosureStep.beforeApplyCases : ClosureStep → Bool
  | .projection .. | .increment .. | .decrement .. => true
  | _ => false

/-- The head of an arm of `applyCasesHead?` with the steps `armSteps` and the body `armTail` after
them that starts with field projections, increments and releases (those of `armSteps` and, when
`armSteps` has no other step, those of `closureApplications` of `armTail`) and then one closure
application whose result is the discriminant of the `cases` block right after it: those steps, and
that application and block (`applyCasesHead?`); `none` for other arms. -/
def nestedApplyCases? (armSteps : Array ClosureStep) (armTail : Expr) :
    MetaM (Option (Array ClosureStep × ClosureStep × ClosureStep)) := do
  let steps ← if armSteps.all ClosureStep.beforeApplyCases then
      pure (armSteps ++ (← closureApplications true [] armTail).1)
    else pure armSteps
  let leading := steps.takeWhile ClosureStep.beforeApplyCases
  let some (application, branch) ← applyCasesHead? (steps.extract leading.size steps.size)
    | return none
  return some (leading, application, branch)

/-- The room of the arms of the `cases` block `branch` of `applyCasesHead?`: the largest room of
an arm, which is the room of its steps (`ownedRoom`) and of the arms of its block in turn for an
arm of `nestedApplyCases?`, and the room of its owned head (`ownedPrefix`) for any other arm, as
`ownedRoom #[branch]` when no arm is of the nested kind. -/
partial def applyCasesRoom (branch : ClosureStep) : MetaM Nat := do
  let .branch _ _ _ _ arms := branch | return 0
  let mut largest := 0
  for (_, _, armSteps, armTail) in arms do
    if let some (steps, _, nested) ← nestedApplyCases? armSteps armTail then
      largest := max largest ((← ownedRoom steps) + (← applyCasesRoom nested))
    else
      largest := max largest (← ownedRoom (ownedPrefix armSteps))
  return largest

/-- The arity `ClosureApplicationHeaderClight.FixedArity` of a closure application of `size`
arguments, its bounds by `decide`. -/
def applicationArity (size : Nat) : MetaM Expr := do
  let sizeE := mkNatLit size
  return mkApp3 (mkConst ``EmitC.ClosureApplicationHeaderClight.FixedArity.mk) sizeE
    (← mkDecideProof (← mkLt (mkNatLit 0) sizeE))
    (← mkDecideProof (← mkLe sizeE (mkConst ``EmitC.RuntimeHeaderClight.closureMaxArgs)))

/-- The application header of the arity `arity` (`EndToEnd.inlineApplicationHeader`) at the
inline-closure header whose build `built` proves, of the type `headerType`. -/
def applicationHeader (built arity headerType : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``Classical.choice [← getLevel headerType]) headerType
    (← mkAppM ``EndToEnd.inlineApplicationHeader #[built, arity])

/-- The argument types `typesType` of a closure application by `CallArgumentTypes.of_check`,
checked by the kernel. -/
def applicationArgumentTypes (typesType : Expr) : MetaM Expr := do
  let #[directContext, argumentList, types] := typesType.getAppArgs
    | throwError "counted: unexpected premise {typesType} of a closure application"
  return mkApp4 (mkConst ``CallArgumentTypes.of_check) directContext argumentList types
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- The room `room` of a closure application (`ApplicationsKeepRoom`, of the type `roomsType`):
`ApplicationsKeepRoom.zero` at `0`, and above it `ApplicationsKeepCounts.keepsRoom` of the counts
in the premise `keeps` (`ApplicationsKeepReady ∧ ApplicationsKeepCounts`). -/
def applicationRoom (keeps : Expr) (room : Nat) (roomsType : Expr) : MetaM Expr := do
  if room == 0 then
    return mkApp (mkConst ``ApplicationsKeepRoom.zero) roomsType.appArg!
  unless (← inferType keeps).isAppOf ``And do
    throwError "counted: an increment after a closure application without its premise"
  let counts ← mkAppM ``And.right #[keeps]
  let keepsRoom := mkAppN (mkConst ``ApplicationsKeepCounts.keepsRoom)
    #[(← instantiateMVars (← inferType counts)).appArg!, counts, mkNatLit room]
  let .forallE _ small _ _ ← whnf (← inferType keepsRoom)
    | throwError "counted: the room of a closure application"
  return mkApp keepsRoom (← mkDecideProof small)

/-- The proof of `ClosureCasesReadyWith … owned borrowed room tagged shared` of a body that starts
with the field projections, nonpersistent increments and releases `steps` of owned or borrowed
locals, at the parameters `casesParameters` of `ClosureCasesReadyWith`, in the program `program`
at the inline-closure header of the certificate `certificate`, whose build `built` proves, and its
room, from `nextReady`, which gives the proof of the body after them on the owned, borrowed and
shared locals after them and its room: one `ClosureCasesReadyWith.projection` per projection
`let y := x.i` (the destination borrowed after it; the projection identifiers by `rfl`, the
emitted-program certificate of the build, the equations by `Eq.refl`, `x` owned or borrowed by
`sourceProof`, the destination fresh among the owned, tagged and shared locals by `decide`), one
`ClosureCasesReadyWith.increment` per increment `inc x n` (`n` copies of `x` in front of the owned
locals; the reference-counting layer of the closure data of `program`, the ownership header of
the build, the count bound by `decide`, `x` by `sourceProof`) and one
`ClosureCasesReadyWith.decrementOwned` per release `dec x 1 c false none` of an owned local (no
borrowed or shared local after it; the decrement declarations of the header, `x` owned by
`memberProof`, the tagged locals owned after it by `decide`, the shared locals empty by
`Eq.refl`), `ClosureCasesReadyWith.decrementOwnedKnown` for one `dec x 1 c false (some n)` (the
same, and the bound on `n` by `decide`), checked by the kernel; the room is that of `nextReady`
plus the counts. -/
def casesStepsReady (casesParameters : Array Expr)
    (program certificate built owned borrowed tagged shared keeps keepsUnreached : Expr)
    (steps : Array ClosureStep)
    (nextReady : Expr → Expr → Expr → TermElabM (Expr × Nat)) : TermElabM (Expr × Nat) := do
  let includes ← closureDataIncludes (← Term.exprToSyntax program) true
  let builtS ← Term.exprToSyntax built
  let nilE ← mkListLit (mkConst ``FVarId) []
  -- The owned, borrowed and shared locals before each step.
  let mut states : Array (Expr × Expr × Expr) := #[]
  let mut state := (owned, borrowed, shared)
  for step in steps do
    states := states.push state
    let (ownedE, borrowedE, sharedE) := state
    match step with
    | .increment objectId count _ _ =>
      let replicated ← mkAppM ``List.replicate #[count, objectId]
      state := (← mkAppM ``HAppend.hAppend #[replicated, ownedE], borrowedE, sharedE)
    | .projection declaration _ =>
      let destination := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      state := (ownedE, ← mkAppM ``List.cons #[destination, borrowedE], sharedE)
    | .decrement objectId _ _ _ =>
      state := (← mkAppM ``List.erase #[ownedE, objectId], nilE, nilE)
    | .apply declaration _ closure arguments _ =>
      let (rest, _) ← ownedErase ownedE (closure :: (← argumentLocals arguments))
      let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
      state := (← mkAppM ``List.cons #[result, rest], nilE, nilE)
    | _ => throwError "counted: a step in front of a closure application read by cases that \
        is no projection, increment, release or closure application"
  let (base, baseRoom) ← nextReady state.1 state.2.1 state.2.2
  let mut proof := base
  let mut room := baseRoom
  for (step, (ownedE, borrowedE, sharedE)) in (steps.zip states).reverse do
    match step with
    | .increment objectId count check next =>
      let .lit (.natVal value) ← Body.kernelWhnf count
        | throwError "counted: an increment by a count that is not a literal"
      proof ← letReady ``ClosureCasesReadyWith.increment casesParameters
        #[ownedE, borrowedE, mkNatLit room, tagged, sharedE, objectId, count, check, next]
        #[← `(($includes).refCount),
          ← `(Classical.choice (CertiLean.EndToEnd.inlineOwnershipHeader $builtS))]
        #[mkDecideProof, sourceProof objectId ownedE borrowedE] proof
      room := room + value
    | .projection declaration next =>
      let value := mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration
      let (``LetValue.oproj, #[_, fieldIndex, objectId, _]) :=
          (← Body.kernelWhnf value).getAppFnArgs
        | throwError "counted: the value of {declaration} is not a projection"
      proof ← letReady ``ClosureCasesReadyWith.projection casesParameters
        #[ownedE, borrowedE, mkNatLit room, tagged, sharedE, declaration, next, fieldIndex,
          objectId]
        #[← `(rfl),
          ← `(Concrete.Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate.ofProgram
            $(← Term.exprToSyntax certificate) [] $builtS)]
        #[reflOfEquation, reflOfEquation, reflOfEquation, sourceProof objectId ownedE borrowedE,
          mkDecideProof, mkDecideProof, mkDecideProof] proof
    | .decrement objectId check objects next =>
      let member : Expr → MetaM Expr := fun _ => do
        let some member ← memberProof objectId ownedE
          | throwError "counted: the released local {objectId} is not owned"
        return member
      let terms := #[← `(⟨fun step => step, fun step => step⟩),
        ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
        ← `(($includes).refCount)]
      let objects ← Body.kernelWhnf objects
      if objects.isAppOfArity ``Option.some 2 then
        proof ← letReady ``ClosureCasesReadyWith.decrementOwnedKnown casesParameters
          #[ownedE, borrowedE, mkNatLit room, tagged, sharedE, objectId, check,
            objects.appArg!, next]
          terms #[mkDecideProof, member, mkDecideProof, reflOfEquation] proof
      else
        unless objects.isAppOf ``Option.none do
          throwError "counted: the object count {objects} of a release is not known"
        proof ← letReady ``ClosureCasesReadyWith.decrementOwned casesParameters
          #[ownedE, borrowedE, mkNatLit room, tagged, sharedE, objectId, check, next]
          terms #[member, mkDecideProof, reflOfEquation] proof
    | .apply declaration next closure arguments size =>
      let consumed ← argumentLocals arguments
      let (rest, perm) ← ownedErase ownedE (closure :: consumed)
      let arity ← applicationArity size
      let ready ← if (← inferType keeps).isAppOf ``And then mkAppM ``And.left #[keeps]
        else pure keeps
      proof ← letReady ``ClosureCasesReadyWith.apply casesParameters
        #[ownedE, borrowedE, mkNatLit room, tagged, sharedE, declaration, next, closure,
          arguments, arity, ← mkListLit (mkConst ``FVarId) consumed, rest] #[]
        #[reflOfEquation, applicationHeader built arity, reflOfEquation, reflOfEquation,
          reflOfEquation, mkDecideProof, applicationArgumentTypes, reflOfEquation,
          fun _ => pure perm, mkDecideProof, mkDecideProof, reflOfEquation, fun _ => pure ready,
          fun _ => pure keepsUnreached, applicationRoom keeps room] proof
    | _ => throwError "counted: a step in front of a closure application read by cases that \
        is no projection, increment, release or closure application"
  return (proof, room)

/-- The proof of `ClosureCasesReadyWith … true owned borrowed room tagged shared` of the body
`let y := f y₁ … yₙ; cases y …` of `applyCasesHead?` (`application` and `branch`), at the
parameters `parameters` of `ClosureOwnedBodyReady` (as for `ownedReady`) and `casesParameters`
of `ClosureCasesReadyWith` (with `applies := true`), for the inline-closure header whose build
`built` proves, the premises `keeps` (`ApplicationsKeepReady`, with `ApplicationsKeepCounts` when
an arm increments), `keepsUnreached` and `returnsConstructors` (`withApplyCases`), and its room
(`applyCasesRoom`): `ClosureCasesReadyWith.applyCases` with the application header of the
arity of the application (`EndToEnd.inlineApplicationHeader`), the argument types by
`CallArgumentTypes.of_check`, the owned locals that the application consumes and their
permutation (`ownedErase`), the object-tag layer `ObjectTagLayer.header` of the header, the room
of the application by `ApplicationsKeepRoom.zero` at room `0` and
`ApplicationsKeepCounts.keepsRoom` above it, the equations, the bound and the distinct names by
`Eq.refl` and `decide`, checked by the kernel, and each arm on the result and the owned locals
that the application leaves: an arm of `nestedApplyCases?` by `casesStepsReady` of its steps and
this proof of the application and block after them, whose room must be the largest, any other by
`ClosureCasesReadyWith.owned` of `ownedReady` of its head (`armReleaseHead` and
`armApplications`), with `armReady` for the body after it and `branchReady` for a last `cases`
block of the head, widened to the largest room (`ClosureOwnedBodyReady.widen`). The room is the
largest room of an arm (`applyCasesRoom`). -/
partial def applyCasesReady (parameters casesParameters : Array Expr)
    (program certificate built globals owned borrowed tagged shared : Expr)
    (keeps keepsUnreached returnsConstructors : Expr) (application branch : ClosureStep)
    (armReady : Array ClosureStep → Expr → TermElabM Expr)
    (branchReady : Array Expr → Expr → Expr → Expr → Expr → List (Expr × Expr) → TermElabM Expr) :
    TermElabM (Expr × Nat) := do
  let .apply declaration _ closure arguments size := application
    | throwError "counted: a case block on the result of a step that is no closure application"
  let fvarIdType := mkConst ``FVarId
  let consumed ← argumentLocals arguments (skipErased := true)
  let (rest, perm) ← ownedErase owned (closure :: consumed)
  let result := mkApp2 (mkConst ``LetDecl.fvarId) (mkConst ``Purity.impure) declaration
  let armOwned ← mkAppM ``List.cons #[result, rest]
  let nilE ← mkListLit fvarIdType []
  let arityE ← applicationArity size
  let counted := (← inferType keeps).isAppOf ``And
  let .branch typeName resultType _ alternatives arms := branch
    | throwError "counted: a closure application whose result no case block reads"
  -- Each arm with its code, proof, room and whether it is of the nested kind.
  let mut armProofs : Array (Expr × Expr × Expr × Nat × Bool) := #[]
  for (alternative, armCode, armSteps, armTail) in arms do
    if let some (steps, nestedApplication, nestedBranch) ← nestedApplyCases? armSteps armTail then
      let (armProof, armRoom) ← casesStepsReady casesParameters program certificate built
        armOwned nilE tagged nilE keeps keepsUnreached steps fun nestedOwned nestedBorrowed nestedShared =>
          applyCasesReady parameters casesParameters program certificate built globals
            nestedOwned nestedBorrowed tagged nestedShared keeps keepsUnreached
            returnsConstructors nestedApplication nestedBranch armReady branchReady
      armProofs := armProofs.push (alternative, armCode, armProof, armRoom, true)
    else
      let head := ownedPrefix armSteps
      let rest := armReady (armSteps.extract head.size armSteps.size) armTail
      if head.isEmpty then
        armProofs := armProofs.push (alternative, armCode,
          ← ownedClosureReady parameters armOwned nilE armCode (← rest), 0, false)
      else
        let (armProof, armRoom) ← ownedReady parameters program certificate built armOwned nilE
          globals (some keeps) head rest armReady branchReady
        armProofs := armProofs.push (alternative, armCode, armProof, armRoom, false)
  let room := armProofs.foldl (fun room arm => max room arm.2.2.2.1) 0
  let roomE := mkNatLit room
  let armsReady ← armProofs.toList.mapM fun (alternative, armCode, armProof, armRoom, nested) => do
    if nested then
      unless armRoom == room do
        throwError "counted: the room {armRoom} of a case block on a closure application in an \
          arm is not the room {room} of the arms"
      return (alternative, armProof)
    let widened ← if armRoom == room then pure armProof else
      pure (mkAppN (mkConst ``ClosureOwnedBodyReady.widen) (parameters ++ #[← ownedAfterDefault,
        ← ownedNatsDefault, armOwned, nilE,
        mkNatLit armRoom, roomE, armCode, ← mkDecideProof (← mkLe (mkNatLit armRoom) roomE),
        armProof]))
    return (alternative, mkAppN (mkConst ``ClosureCasesReadyWith.owned)
      (casesParameters ++ #[armOwned, nilE, roomE, tagged, nilE, armCode, widened]))
  let includes ← closureDataIncludes (← Term.exprToSyntax program) true
  let layer (layerType : Expr) : TermElabM Expr := do
    let layerS ← `(CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagLayer.header
      $(← Term.exprToSyntax certificate) [] $(← Term.exprToSyntax built) ($includes).isScalar)
    let layer ← Term.elabTermEnsuringType layerS layerType
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars layer
  let ready ← if counted then mkAppM ``And.left #[keeps] else pure keeps
  let given (value : Expr) : Expr → TermElabM Expr := fun _ => pure value
  let refl (equation : Expr) : TermElabM Expr := reflOfEquation equation
  let decided (type : Expr) : TermElabM Expr := mkDecideProof type
  unless room == 0 || counted do
    throwError "counted: an increment in an arm after a closure application without its premise"
  let joins (joinsType : Expr) : TermElabM Expr := do
    let joins ← Module.memPredicate joinsType
    Module.forallMem joinsType.bindingDomain! joins (← armsReady.mapM fun (alternative, _) => do
      return (alternative, ← reflOfEquation (mkApp joins alternative).headBeta))
  let armsProof (armsType : Expr) : TermElabM Expr := do
    Module.forallMem armsType.bindingDomain! (← Module.memPredicate armsType) armsReady
  let closing : Array (Expr → TermElabM Expr) :=
    #[refl, fun header => applicationHeader built arityE header, refl, refl, refl, decided,
      fun types => applicationArgumentTypes types, fun box => erasedBoxProof built box, refl,
      given perm, decided, decided, refl, given ready, given keepsUnreached,
      fun rooms => applicationRoom keeps room rooms,
      given returnsConstructors, layer, refl, joins, armsProof]
  let constructor := mkConst ``ClosureCasesReadyWith.applyCases
  let start := casesParameters ++ #[owned, borrowed, roomE, tagged, shared, declaration,
    typeName, resultType, alternatives, closure, arguments, arityE,
    ← mkListLit fvarIdType consumed, rest]
  let mut type ← Meta.instantiateForall (← inferType constructor) start
  let mut premises := #[]
  for close in closing do
    let .forallE _ premiseType body _ := type
      | throwError "counted: unexpected ClosureCasesReadyWith.applyCases"
    let premise ← close premiseType
    premises := premises.push premise
    type := body.instantiate1 premise
  return (mkAppN constructor (start ++ premises), room)

/-- The leading field projections, nonpersistent increments `inc x n c false` with
`n ≤ LEAN_RC_INC_MAX`, releases (`ClosureStep.beforeApplyCases`) and closure applications of the
steps `steps` (`closureApplications`) before their last closure application, and the steps from
that application on. -/
def leadingSteps (steps : Array ClosureStep) : Array ClosureStep × Array ClosureStep :=
  let leading := steps.takeWhile fun step => step.beforeApplyCases || step matches .apply ..
  let size := Id.run do
    let mut size := leading.size
    for index in [:leading.size] do
      if leading[index]?.any (· matches .apply ..) then size := index
    return size
  (steps.extract 0 size, steps.extract size steps.size)

end CertiLean.Tactic.Certify.Counted
