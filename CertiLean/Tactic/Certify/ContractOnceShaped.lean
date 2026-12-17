/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.OnceShapedModule
import CertiLean.Tactic.Certify.Shaped

/-!
# Members with an object `cases` on the contract module route at once reads

At the inline-closure header, a module whose bodies read once cells and have neither arithmetic
of `lean.h` nor count steps may have members with an object `cases` on a parameter
(`Shaped.memberShape?`). The route then certifies every member by the counted shaped validator
(`BodyModule.validateCountedShapedAtWith checkObjectCases false` with the leaf check
`ContractLine.checkCounted [] []`), at the shape context of its name in the signature of the
module (`Module.addSignature`), and states the claim
`EndToEnd.HeaderContractOnceShapedModuleCallRefines` from
`Closing.Input.CalleeEntryReady.contractOnceShapedModuleCallRefinesTied_linked`.

* `members`: the shaped members of the module.
* `unclaimedCall?`: a call that the shape checker rejects, named before the kernel evaluation.
* `bodyReady`: the statement and the proof of `CountedShapedReadyAt` of the body of a member at an
  entry world and an entry heap, by one kernel evaluation of the validator.
* `callee`: the premise `callees` of the theorem at a member, from that proof.
-/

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
validator of the route checks the reads as `once` nodes. -/
def members (declarations : List (Decl .impure)) (targetNames : Array (Option Name))
    (onceNames : Array Name) : MetaM (List Module.ShapedMember) :=
  declarations.filterMapM fun declaration => match declaration.value with
    | .code code =>
        Shaped.memberShape? declaration code (targetNames ++ onceNames.map some) (others := true)
    | .extern _ => pure none

/-- The members of the signature for the declarations among `declarations` without an object
`cases` whose calls pass one of their parameters at the parameter of a member of `shaped`, or of
such a declaration again (`Shaped.memberClaims`): each such parameter with all the constructors
of its inductive type, the first as `Module.ShapedMember.parameter` and the others as
`Module.ShapedMember.others`, so that the shape checker (`checkModule`) takes the calls. -/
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
      return some
        { declaration := declaration, parameter := parameter, typeName := typeName,
          constructors := constructors, others := others : Module.ShapedMember }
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

/-- The premise `callees` of `contractOnceShapedModuleCallRefinesTied_linked` at a member, of the
type `type` (`∃ callee, ...`): the generated callee `calleeE`, its declaration and base context by
`rfl`, the lookup `lookup`, the cells' calls `externs` and the body `ready`. -/
def callee (type calleeE lookup externs ready : Expr) : TermElabM Expr := do
  let proof ← Term.elabTermEnsuringType
    (← `(⟨$(← Term.exprToSyntax calleeE), rfl, rfl, $(← Term.exprToSyntax lookup),
      $(← Term.exprToSyntax externs), $(← Term.exprToSyntax ready)⟩)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars proof

end CertiLean.Tactic.Certify.ContractOnceShaped
