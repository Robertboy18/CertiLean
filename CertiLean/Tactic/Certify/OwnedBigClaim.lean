/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Simulation.Contract.CountedLine

public import CertiLean.Contract.Owned.BigOwners
public import CertiLean.Tactic.Certify.CheckedDecl
public import CertiLean.Tactic.Certify.Module

/-!
# The owned-big claim of the linked drops route

The claim of the linked drops route
(`Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked`) holds from big numbers
at every parameter that the body drops or passes to a member, so at a parameter whose type is not
`Nat` or `Int` it holds only where that parameter has no heap value. `add` states and proves, at the
premises of that claim, the claim at the owned locals beside the big numbers
(`OwnedBigCallRefinesAtPrims`), whose big numbers are only the `Nat` and `Int` parameters
(`numberParameters?`), by `Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefines_linked`
with one kernel evaluation of its test `accepted`: the profile of the body has the literal, count
and decrement facts, the program has no globals in the function, and `checkOwnedBig` accepts the
body at the module's call table, with the run test of `BodyProfile.checkRun` at the witnesses `leaf`
and `value leaf`. When that test fails and members of the module call members, `add` takes
`Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked` instead, with the owners
`ownersOf` (the members that call members), their big numbers by `numberParameters?` at `f` and by
`monoNumberParameters?` at the others, one kernel evaluation of `BodyModule.ownedBigMember` at
each of the owners and one of the test of the body at the calls of `ownedCallArguments`. When the
first test fails and the body increments owned or borrowed locals, `add` tries before the owners
`Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked` at the room
`incrementRoom` for them, whose claim `OwnedBigCallRefinesFromAtPrims room 0` holds from every
caller world whose counts have that room (`CountsReady room`): a claim by compiler IR → C refinement under that
premise. The theorems hold for every program; `add` is the front end, and the kernel's check of the
theorem it adds is the evidence for the function at hand.
-/

@[expose] public meta section

namespace CertiLean.Tactic.Certify.OwnedBigClaim

open Lean Meta Elab
open Lean.Elab.Term (TermElabM)
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The impure parameters among `parameters` of the declaration `f` whose source types are `Nat`
or `Int`, or `none` when `f` is not a declaration of the environment or its source binders are not
one per impure parameter. -/
def numberParameters? (f : Name) (parameters : List (Param .impure)) :
    MetaM (Option (List FVarId)) := do
  let some info := (← getEnv).find? f | return none
  forallTelescope info.type fun xs _ => do
    if xs.size != parameters.length then return none
    let mut numbers := []
    for (x, parameter) in xs.toList.zip parameters do
      let type ← inferType x
      if type.isConstOf ``Nat || type.isConstOf ``Int then
        numbers := numbers ++ [parameter.fvarId]
    return some numbers

/-- The impure parameters of the declaration `declaration` whose types in the declaration of the
same name of the compiler's mono phase (`getMonoDecl?`, at the same positions, which `toImpure`
keeps) are `Nat` or `Int`, or `none` when there is no such declaration or it has other parameters.
A declaration that the compiler adds (as a `_redArg` of reduced arity) has one there and none in
the environment. -/
def monoNumberParameters? (declaration : Decl .impure) : CoreM (Option (List FVarId)) := do
  let some mono ← getMonoDecl? declaration.name | return none
  unless mono.params.size == declaration.params.size do return none
  return some ((declaration.params.toList.zip mono.params.toList).filterMap
    fun (parameter, monoParameter) =>
      if monoParameter.type.isConstOf ``Nat || monoParameter.type.isConstOf ``Int then
        some parameter.fvarId
      else none)

/-- The room for increments that `checkOwnedBigIncOn` needs at `code`: the sum of the counts of the
nonpersistent increments along the path of `code` that has the largest sum. -/
partial def incrementRoom : Code .impure → Nat
  | .let _ next | .oset _ _ _ next _ | .uset _ _ _ next _ | .sset _ _ _ _ _ next _
  | .setTag _ _ next _ | .dec _ _ _ _ _ next _ | .del _ next _ => incrementRoom next
  | .inc _ count _ persistent next _ => (if persistent then 0 else count) + incrementRoom next
  | .cases cases =>
      cases.alts.foldl (fun room alternative => max room (incrementRoom alternative.getCode)) 0
  | _ => 0

/-- The owners of the module `declarations`: the names of its declarations whose counted `let`s
(`ContractLine.countedLets`) call a declaration of the module, in order. The other declarations
call none, so `callsAvoidOwners` holds at them. -/
def ownersOf (declarations : List (Decl .impure)) : List Name :=
  declarations.filterMap fun d => match d.value with
    | .code code =>
        if (ContractLine.countedLets code).any fun declaration => match declaration.value with
            | .fap name _ => declarations.any (·.name == name)
            | _ => false then
          some d.name
        else none
    | .extern _ => none

/-- The function `fun name => ((table.lookup name).getD [])` of the names of a module to the big
numbers of its owners, from the list `table` of the owners with their big numbers. -/
def bigsOfE (table : List (Name × List FVarId)) : MetaM Expr := do
  let fvarIdType := mkConst ``FVarId
  let fvarIds (ids : List FVarId) : MetaM Expr :=
    mkListLit fvarIdType (ids.map fun fvarId => mkApp (mkConst ``FVarId.mk) (toExpr fvarId.name))
  let entries ← table.mapM fun (name, ids) => do mkAppM ``Prod.mk #[toExpr name, ← fvarIds ids]
  let tableE ← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkApp (mkConst ``List [0]) fvarIdType])
    entries
  withLocalDeclD `name (mkConst ``Name) fun name => do
    mkLambdaFVars #[name] (← mkAppM ``Option.getD
      #[← mkAppM ``List.lookup #[name, tableE], ← mkListLit fvarIdType []])

/-- The proof of the premise `ownersType` (`ownersChecked` of
`Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked`) for the members `members`
with the list `membersE` of their inputs and the owners `owners`: at every entry world and entry
heap, for each member named in `owners` `Closing.Input.LineCalleeReady.checkedCallee` at its callee
on the line route with the test of the premise decided by the kernel, and for the others the
kernel's proof that the member is not in `owners` (`List.forall_mem_map`, `Module.forallMem`). -/
def ownersCheckedE (ownersType : Expr) (members : Array Module.Member) (membersE : Expr)
    (owners : List Name) : MetaM Expr := do
  let inputType := mkConst ``Closing.Input
  let declarationOf := mkConst ``Closing.Input.declaration
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  forallBoundedTelescope ownersType (some 2) fun xs body => do
    let p ← Module.memPredicate body
    let pMember ← withLocalDeclD `member inputType fun member =>
      mkLambdaFVars #[member] (mkApp p (mkApp declarationOf member)).headBeta
    let proofs ← members.toList.mapM fun member => do
      let .forallE _ ownerType goal _ := (mkApp pMember member.input).headBeta
        | throwError "unexpected premise{indentExpr ownersType}"
      if goal.hasLooseBVars then throwError "unexpected premise{indentExpr ownersType}"
      unless owners.contains member.name do
        let notOwner ← mkDecideProof (mkNot ownerType)
        return (member.input, ← withLocalDeclD `owner ownerType fun owner => do
          mkLambdaFVars #[owner]
            (mkApp4 (mkConst ``absurd [Level.zero]) ownerType goal owner notOwner))
      let .app (.app (.const ``Exists _) calleeType) (.lam _ _ conjunction _) := goal
        | throwError "unexpected premise{indentExpr goal}"
      let some (_, rest) := conjunction.and? | throwError "unexpected premise{indentExpr goal}"
      let some (_, rest) := rest.and? | throwError "unexpected premise{indentExpr goal}"
      let some (lookupType, checkType) := rest.and?
        | throwError "unexpected premise{indentExpr goal}"
      let some (_, lookupLeft, _) := lookupType.eq?
        | throwError "unexpected premise{indentExpr goal}"
      let some (_, checkLeft, _) := checkType.eq?
        | throwError "unexpected premise{indentExpr goal}"
      let proof := mkAppN (mkConst ``Closing.Input.LineCalleeReady.checkedCallee)
        #[member.input, member.ready, calleeType.appFn!.appArg!, calleeType.appArg!,
          lookupLeft.appFn!, Module.lookupOf member, .lam `callee calleeType checkLeft .default,
          refl]
      return (member.input, .lam `owner ownerType proof .default)
    let mapped ← mkAppOptM ``List.forall_mem_map
      #[none, none, some declarationOf, some membersE, some p]
    mkLambdaFVars xs (← mkAppM ``Iff.mpr #[mapped, ← Module.forallMem inputType pMember proofs])

/-- Add `ns ++ owned_big`, the claim at the owned locals beside the big numbers of the declaration
`f` with the impure declaration `declaration`, the input `inputE` and the readiness `readyE`, from
the first twenty arguments `arguments` of the linked drops claim of `f`, the call table
`BodyModule.ofTargets programE functionsE targetsE` and the profile `profileOf entry entryHeap` of
the body at every entry world and heap. The big numbers are the `Nat` and `Int` parameters of `f`.
First by `Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefines_linked`; when the kernel
rejects that and the body has the room `incrementRoom` above 0 for increments, by
`Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked` at that room (the claim
`OwnedBigCallRefinesFromAtPrims room 0`, from callers whose counts have the room); when the kernel
rejects these and members of the module (`members`, with the declarations `declarations`) call
members, by `Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked` at the owners
`ownersOf declarations`, whose big numbers are their `Nat` and `Int` parameters
(`monoNumberParameters?`), at the fuel of the largest of their bodies. `none` when every parameter
of `f` is a big number (the linked drops claim has no other), when the big numbers are not known,
or when building or checking both theorems fails (with the environment restored, so the claim of
the route stays as it is); else the kernel's heartbeats. -/
def add (hooks : Module.Hooks) (ns f : Name) (declaration : Decl .impure)
    (members : Array Module.Member) (declarations : List (Decl .impure))
    (inputE readyE : Expr) (arguments : Array Expr) (programE functionsE targetsE : Expr)
    (profileOf : Expr → Expr → MetaM Expr) : TermElabM (Option Nat) := do
  let some bigs ← numberParameters? f declaration.params.toList | return none
  if declaration.params.all (bigs.contains ·.fvarId) || arguments.size != 20 then return none
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let attempt (owners : List Name) (room : Nat := 0) : TermElabM (Option Nat) := do
    let theoremName := if 0 < room then
        ``Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked
      else if owners.isEmpty then
        ``Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefines_linked
      else ``Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked
    let statement ← inferType (mkConst theoremName)
    let next (arguments : Array Expr) : MetaM Expr := do
      let .forallE _ binder _ _ ← Meta.instantiateForall statement arguments
        | throwError "unexpected statement {statement}"
      return binder
    let bodyE := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) inputE readyE
    let mut all := #[arguments[0]!, arguments[1]!, bodyE] ++ arguments.extract 2 20
    all := all.push (← forallBoundedTelescope (← next all) (some 2) fun xs _ => do
      mkLambdaFVars xs (← profileOf xs[0]! xs[1]!))
    all := all.push (mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE)
    for _ in [0:2] do
      all := all.push (← mkAppOptM ``Option.none #[(← next all).appArg!])
    let leaf := mkConst ``BodyWitness.leaf
    all := all ++ #[mkConst ``Bool.false,
      ← mkListLit (mkConst ``BodyWitness) [leaf, mkApp (mkConst ``BodyWitness.value) leaf],
      ← mkListLit (mkConst ``FVarId)
        (bigs.map fun fvarId => mkApp (mkConst ``FVarId.mk) (toExpr fvarId.name)),
      toExpr (match declaration.value with | .code code => code.size + 1 | .extern _ => 1)]
    if 0 < room then all := all.push (toExpr room)
    unless owners.isEmpty do
      let mut table : Array (Name × List FVarId) := #[]
      let mut memberFuel := 1
      for d in declarations do
        unless owners.contains d.name do continue
        let some memberBigs ← if d.name == f then pure (some bigs) else monoNumberParameters? d
          | return none
        table := table.push (d.name, memberBigs)
        memberFuel := max memberFuel
          (match d.value with | .code code => code.size + 1 | .extern _ => 1)
      all := all.push (toExpr owners)
      all := all.push (← mkExpectedTypeHint refl (← next all))
      all := all.push (← mkDecideProof (← next all))
      all := all ++ #[← bigsOfE table.toList, toExpr memberFuel]
      all := all.push (← ownersCheckedE (← next all) members arguments[2]! owners)
    all := all.push (← forallTelescope (← next all) fun xs accepted => do
      mkLambdaFVars xs (← mkExpectedTypeHint refl accepted))
    let type ← Meta.instantiateForall statement all
    some <$> hooks.addTheorem (ns ++ `owned_big) type (mkAppN (mkConst theoremName) all)
      (if 0 < room then
        s!"The claim of `{f}` at the owned locals beside the big numbers from a room for \
          {room} increments (`OwnedBigCallRefinesFromAtPrims {room} 0`), a claim at compiler IR → C refinement \
          under the premise `CountsReady {room}` of the caller world, with big numbers only at \
          its `Nat` and `Int` parameters: \
          `Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked` at the \
          premises of `{ns ++ `refines}`, the call table of its body, the run witnesses `leaf` \
          and `value leaf`, the room of its increments and the test `accepted` decided by the \
          kernel."
      else if owners.isEmpty then
        s!"The claim of `{f}` at the owned locals beside the big numbers \
          (`OwnedBigCallRefinesAtPrims`), with big numbers only at its `Nat` and `Int` \
          parameters: `Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefines_linked` \
          at the premises of `{ns ++ `refines}`, the call table of its body, the run witnesses \
          `leaf` and `value leaf`, and the test `accepted` decided by the kernel."
      else
        s!"The claim of `{f}` at the owned locals beside the big numbers \
          (`OwnedBigCallRefinesAtPrims`), with big numbers only at its `Nat` and `Int` \
          parameters: `Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked` \
          at the premises of `{ns ++ `refines}`, the call table of its body, the run witnesses \
          `leaf` and `value leaf`, the members {owners} that release owned locals beside their \
          `Nat` and `Int` parameters, and the tests of their bodies and of `accepted` decided by \
          the kernel.")
  let try? (owners : List Name) (room : Nat := 0) : TermElabM (Option Nat) :=
    attemptOr (attempt owners room) fun error => do
      claimFails (ns ++ `owned_big) error
      return none
  if let some heartbeats ← try? [] then return some heartbeats
  let room := match declaration.value with | .code code => incrementRoom code | .extern _ => 0
  if 0 < room then
    if let some heartbeats ← try? [] room then return some heartbeats
  let owners := ownersOf declarations
  if owners.isEmpty then return none
  try? owners

end CertiLean.Tactic.Certify.OwnedBigClaim
