/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.EndToEnd.Contract.OnceShapedModule
public meta import CertiLean.Simulation.Concrete.Body.Scalar.FreeRun

public import CertiLean.EndToEnd.Contract.OnceShapedModule
public import CertiLean.Tactic.Certify.Shaped

/-!
# Members with an object `cases` on the contract module route at once reads

At the inline-closure header, a module whose bodies read once cells and have neither arithmetic
of `lean.h` nor count steps may have members with an object `cases` on a parameter
(`Shaped.memberShape?`). The route then certifies every member by the counted shaped validator
(`BodyModule.validateCountedShapedAtWith checkObjectCases false` with the leaf check
`ContractLine.checkCounted [] []`), at the shape context of its name in the signature of the
module (`Module.addSignature`), and states the claim
`EndToEnd.HeaderContractOnceShapedModuleCallRefines` from
`Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked`. With count steps
and no once reads, the module may have members with self calls in tail position that call no
other member (`tailLeaves`); the route certifies each of those alone, at the table without its own
name and with its self tail calls as holes (`validateCountedShapedAtWith checkObjectCases true`).

* `members`: the shaped members of the module.
* `unclaimedCall?`: a call that the shape checker rejects, named before the kernel evaluation.
* `bodyReady`: the statement and the proof of `CountedShapedReadyAt` of the body of a member at an
  entry world and an entry heap, by one kernel evaluation of the validator.
* `tailLeaves`: the members with self tail calls that call no other member, certified alone.
* `callee`: the premise `callees` of the theorem at a member, from that proof.
-/

public meta section

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic

namespace CertiLean.Tactic.Certify.ContractOnceShaped

/-- The shaped members (`Shaped.memberShape?`) among the declarations `declarations` of a module
at the call targets `targetNames` and the once targets `onceNames`, whose arms may have object
`cases` on other parameters (`Module.ShapedMember.others`). The search of
`Shaped.candidate?` runs without node checks and without once targets, so the once targets are
among its call targets there: a read of a once cell is then a call node, which leaves no hole. The
validator of the route checks the reads as `once` nodes. With the leaves `leaves` of a module with
count steps (`tailLeaves`), the members other than those leaves, with increments and decrements
that need not be persistent, each with the tree shape of a leaf or of such a member that it passes
a tree field of its parameter to, again until no member gains a tree shape. -/
def members (declarations : List (Decl .impure)) (targetNames : Array (Option Name))
    (onceNames : Array Name) (leaves : List Module.ShapedMember := []) :
    MetaM (List Module.ShapedMember) := do
  let shapes (trees : List Module.ShapedMember) : MetaM (List Module.ShapedMember) :=
    declarations.filterMapM fun declaration => match declaration.value with
      | .code code =>
          if leaves.any (·.declaration.name == declaration.name) then pure none
          else
            Shaped.memberShape? declaration code (targetNames ++ onceNames.map some)
              (others := true) (counts := !leaves.isEmpty) (trees := trees)
      | .extern _ => pure none
  let mut found ← shapes leaves
  for _ in declarations do
    if leaves.isEmpty then break
    let next ← shapes (leaves ++ found.filter (·.recursive.isSome))
    if (next.map (·.recursive.isSome)) == found.map (·.recursive.isSome) then break
    found := next
  return found

/-- The members of the signature for the declarations among `declarations` without an object
`cases` whose calls pass one of their parameters at the parameter of a member of `shaped`, or of
such a declaration again (`Shaped.memberClaims`): each such parameter with all the constructors
of its inductive type, the first as `Module.ShapedMember.parameter` and the others as
`Module.ShapedMember.others`, the first with the tree shape of the member it is passed to, if that
member has one (`Shaped.treeArguments`), so that the shape checker (`checkModule`) takes the
calls. -/
def claimMembers (declarations : List (Decl .impure)) (shaped : List Module.ShapedMember) :
    MetaM (List Module.ShapedMember) := do
  let mut claims : List Module.ShapedMember := []
  for _ in declarations do
    let known := shaped ++ claims
    let added ← declarations.filterMapM fun declaration => do
      if known.any (·.declaration.name == declaration.name) then return none
      let .code code := declaration.value | return none
      let (parameter, typeName, constructors) :: others ←
          Shaped.memberClaims declaration.params known code []
        | return none
      -- At the parameter of a member with the tree shape, the claim is that tree shape.
      let recursive := ((Shaped.treeArguments known code).find? (·.1 == parameter)).map (·.2)
      return some
        { declaration := declaration, parameter := parameter, typeName := typeName,
          constructors := constructors, recursive, others := others : Module.ShapedMember }
    if added.isEmpty then break
    claims := claims ++ added
  return claims

/-- The `let` values of the code `code`, through its `cases`, increments, decrements and join
points. -/
partial def letValues : Code .impure → List (LetValue .impure)
  | .let declaration next => declaration.value :: letValues next
  | .inc _ _ _ _ next _ | .dec _ _ _ _ _ next _ => letValues next
  | .jp declaration next => letValues declaration.value ++ letValues next
  | .cases cases => cases.alts.toList.flatMap (letValues ·.getCode)
  | _ => []

/-- The first call in the bodies of `declarations` that passes, at a parameter that the shape
context of a member of `members` claims (`Shaped.memberArguments`), a local that the shape context
of the caller does not claim (`Module.ShapedMember.claimedLocals`; nothing for a declaration that
is not among `members`): the caller, the member and the local. The shape checker (`checkModule`)
rejects such a call: the argument has no shape (`argumentShape`), which implies no claimed shape
(`argumentsFit`). -/
def unclaimedCall? (declarations : List (Decl .impure)) (members : List Module.ShapedMember) :
    Option (Name × Name × FVarId) :=
  declarations.findSome? fun declaration => match declaration.value with
    | .code code =>
        let claimed := ((members.find? (·.declaration.name == declaration.name)).map
          Module.ShapedMember.claimedLocals).getD []
        (letValues code).findSome? fun value => match value with
          | .fap callee _ =>
              (Shaped.memberArguments members value).findSome? fun (argument, _) =>
                if claimed.contains argument then none
                else some (declaration.name, callee, argument)
          | _ => none
    | .extern _ => none

/-- The names of the declarations among `declarations` whose bodies have an increment or a
decrement that is not persistent (`Module.persistentCounts`), which `Shaped.memberShape?`
rejects. -/
def countedNames (declarations : List (Decl .impure)) : List Name :=
  declarations.filterMap fun declaration => match declaration.value with
    | .code code => if Module.persistentCounts code then none else some declaration.name
    | .extern _ => none

/-- The claims of the object `cases` of the route: constructor shapes. -/
def claimsE : TermElabM Expr := do
  let claims ← Term.elabTerm
    (← `(fun claimed : CertiLean.Simulation.Concrete.Heap.ObjectShape =>
      ∃ layouts, claimed = .constructor layouts)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars claims

/-- The leaf check of the route: `ContractLine.checkCounted [] []`. -/
def leafE : Expr :=
  mkApp2 (mkConst ``ContractLine.checkCounted)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Name))
    (mkApp (mkConst ``List.nil [0]) (mkApp (mkConst ``Decl) (mkConst ``Purity.impure)))

/-- The witness of the body `code` of the member `name` under `search`: for a shaped member on the
parameters `parameters?` (the parameter of its object `cases` and its other claimed parameters),
that of `Shaped.tailWitnessAt` at them, else `ShapedWitness.body` of the witness of `Body.search`,
with its short form; `none` when the search leaves holes. -/
def witness (search : Body.SearchContext) (name : Name) (parameters? : Option (List FVarId))
    (code : Code .impure) (codeE : Expr) : MetaM (Option (Expr × Format)) := do
  if let some parameters := parameters? then
    return ← Shaped.tailWitnessAt parameters search name code
  let (searched, holes) ← (Body.search search codeE).run #[]
  unless holes.isEmpty do return none
  return some (mkApp (mkConst ``ShapedWitness.body) (← Body.witnessExpr searched),
    "body (" ++ Body.witnessFormat searched ++ ")")

/-- The statement and the proof of `CountedShapedReadyAt` at the constructor claims, the shapes
`shapesE`, no self tail call and the leaf check `leafE`, from the theorem
`BodyModule.validateCountedShapedAtWith_sound` at `checkObjectCases_sound_claims` and the program
certificate `certificate`, on the check
`BodyModule.validateCountedShapedAtWith checkObjectCases false leafE profileE layerE shapesE P
callee witness code` of the module `moduleE` (`validE`), which the kernel evaluates. -/
def bodyReady (certificate validE : Expr) : TermElabM (Expr × Expr) := do
  let soundE ← mkConstWithFreshMVarLevels ``BodyModule.validateCountedShapedAtWith_sound
  let (arguments, binders, conclusion) ← forallMetaTelescopeReducing (← inferType soundE)
  let names ← forallTelescopeReducing (← inferType soundE) fun xs _ =>
    xs.mapM (·.fvarId!.getUserName)
  let arg (name : Name) : MetaM Expr := do
    let some (_, argument) := (names.zip arguments).find? (·.1 == name)
      | throwError "BodyModule.validateCountedShapedAtWith_sound has no argument {name}"
    return argument
  let checked := arguments.back!
  unless ← isDefEq (← inferType checked) (← mkEq validE (mkConst ``Bool.true)) do
    throwError "the check{indentExpr validE}\nis not that of \
      BodyModule.validateCountedShapedAtWith_sound"
  checked.mvarId!.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool)
    (mkConst ``Bool.true))
  (← arg `claims).mvarId!.assign (← claimsE)
  unless ← isDefEq (← arg `certified) certificate do
    throwError "the certificate{indentExpr certificate}\nis not one of \
      BodyModule.validateCountedShapedAtWith_sound"
  let objectSound ← arg `objectSound
  let soundType ← instantiateMVars (← inferType objectSound)
  objectSound.mvarId!.assign (← forallTelescopeReducing soundType fun xs _ => do
    mkLambdaFVars xs (← mkAppM ``checkObjectCases_sound_claims #[xs.back!]))
  let _ := binders
  let value ← instantiateMVars (mkAppN soundE arguments)
  let type ← instantiateMVars conclusion
  if value.hasMVar || type.hasMVar then
    let open_ ← (names.zip arguments).filterM fun (_, argument) => do
      return (← instantiateMVars argument).hasMVar
    throwError "the body check of a member has metavariables at {open_.map (·.1)}"
  return (type, value)

/-- Whether `declarations` are two declarations one of which has the body
`let y := g arguments; return x` for the other one `g`. -/
def wrapperPair (declarations : List (Decl .impure)) : Bool :=
  declarations.length == 2 && declarations.any fun declaration =>
    match declaration.value with
    | .code (.let value (.return _)) =>
      match value.value with
      | .fap callee _ => callee != declaration.name && declarations.any (·.name == callee)
      | _ => false
    | _ => false

/-- The check `leaves` of `EndToEnd.tailLeaf` of the declaration `d` of `P` with the body `code`:
every `let` applies only the name of `d` or names of no declaration of `P`, and no function
partially. -/
def leafCheck (P : List (Decl .impure)) (d : Decl .impure) (code : Code .impure) : Bool :=
  letsAll
    (EndToEnd.letCallsOnly fun name =>
      decide (name = d.name) || P.all fun d' => !decide (d'.name = name))
    code

/-- The members of the module among `declarations` that are leaves of its call graph with self
calls in tail position: those whose body calls the declaration itself in tail position
(`SelfTail.tailCall`), calls no other declaration of the module and makes no partial application
(`leafCheck`, which the kernel checks again), and is a counted member with the tree shape at the
call targets `headerNames` (`Shaped.countedMember?`, which needs an increment or a decrement that
is not persistent). The
route certifies each of them alone, at the table without its own name
(`EndToEnd.functionsWithout`), with its self tail calls as holes (`tails = true`). None in a
module of two declarations one of which is a wrapper of the other (`wrapperPair`): the wrapper
route takes those. -/
def tailLeaves (declarations : List (Decl .impure)) (headerNames : Array (Option Name)) :
    MetaM (List Module.ShapedMember) := do
  if wrapperPair declarations then return []
  declarations.filterMapM fun declaration => do
    let .code code := declaration.value | return none
    unless SelfTail.tailCall declaration.name code && leafCheck declarations declaration code do
      return none
    Shaped.countedMember? declaration headerNames

/-- The premise `callees` of `contractOnceShapedModuleCallRefinesTied_linked` at a member, of the
type `type` (`∃ callee, ...`): the generated callee `calleeE`, its declaration and base context by
`rfl`, the lookup `lookup`, the cells' calls `externs` and the body `ready`, certified in the module
(the first alternative), or, with the proof `member?` that the member's input is one of the
module's, certified alone (the second alternative, by `EndToEnd.tailLeaf`), whose other premises
(distinct parameter and declaration names, `leafCheck` and the shape checker at the declaration
alone) the kernel decides. -/
def callee (type calleeE lookup externs ready : Expr) (member? : Option Expr := none) :
    TermElabM Expr := do
  let readyS ← Term.exprToSyntax ready
  let body ← match member? with
    | some member =>
      `(Or.inr ⟨_, EndToEnd.tailLeaf _
        (List.mem_map_of_mem (f := EndToEnd.Closing.Input.declaration)
          $(← Term.exprToSyntax member)) _ _ $readyS⟩)
    | none => `(Or.inl $readyS)
  let proof ← Term.elabTermEnsuringType
    (← `(⟨$(← Term.exprToSyntax calleeE), rfl, rfl, $(← Term.exprToSyntax lookup),
      $(← Term.exprToSyntax externs), $body⟩)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  for goal in ← getMVars proof do
    unless ← goal.isAssigned do
      goal.assign (← mkDecideProof (← instantiateMVars (← goal.getType)))
  instantiateMVars proof

end CertiLean.Tactic.Certify.ContractOnceShaped
