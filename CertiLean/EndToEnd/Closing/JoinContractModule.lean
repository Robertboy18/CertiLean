/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinContractMembers
import CertiLean.EndToEnd.Closing.ScalarMember

/-!
# The contract route of a module of inputs with join points, at the kernel's checks

`Closing.Input.CalleeEntryReady.joinContractMembersDataRefines_linked` is
`Closing.Input.CalleeEntryReady.joinContractMembersRefines_linked` at a module of inputs, with
premises that the kernel decides:

* `Closing.Input.joinContractMembersCheck`: the `let` check `joinStepCheck` at the profile
  `BodyProfile.headerContractOver` and a call table over the contract map, or
  `ScalarPrefix.readCheck`, or `JoinMemberCall.check` at the same profile over a call table of
  the members;
* the module is the declarations of a list of inputs with distinct names, none an extern of the
  source model; the contract map maps none of them (an `Option.isNone` check); its bodies pass
  `checkModule` under a shape signature with no result shape for a modeled extern; the call table
  of the members is `moduleFunctions` of some of them, each with a contract member claim.

The theorem covers the bodies with no member calls as well (no callees), so the members of a
module are certified bottom up: each claim is a member claim of the next body.

Claim level (1) under the contract scope, for every input, module, shape signature, member claims,
shape context, claim context, list of links, selection, call tables and body that the checks
accept.
-/

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace Closing

namespace Input

variable {input : Input} {shapes : ShapeContext}

variable (input) in
/-- The `let` check of the contract route of a body with join points and calls of members, which
the kernel evaluates: at the profile `BodyProfile.headerContractOver` over the arities of the
module `P`, a call `let` or a projection or unbox `let` at the call table `calls` over the contract
map (`joinStepCheck`), a field read (`ScalarPrefix.readCheck`), or a call `let` of a member at the
call table `module`, the shape signature `signature`, the shape context `shapes` and the parameter
claims `memberClaims` (`JoinMemberCall.check`). -/
noncomputable def joinContractMembersCheck (inline : input.inlineClosure = true)
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers} (P : List (Decl .impure))
    (calls : BodyModule input.program
      (input.contractCellFunctions links selection false intIds (fun _ => none) []))
    {table : Name → Option Clight.Function} (module : BodyModule input.program table)
    (signature : ShapeSignature) (shapes : ShapeContext) (memberClaims : Name → ClaimContext)
    (declaration : LetDecl .impure) : Bool :=
  joinStepCheck
      (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls P)
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection))
      calls P input.directContext input.function declaration ||
    ScalarPrefix.readCheck declaration ||
    JoinMemberCall.check
      (BodyProfile.headerContractOver input inline (GlobalInfo.ofDecls P)
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection))
      module P input.directContext input.function signature shapes memberClaims declaration

/-- `joinContractMembersCheck` is sound: a `let` that it accepts is a call `let` of `P` over the
contract map (`JoinCallStep`), a projection or unbox `let` (`JoinDataStep`), a field read of
`ScalarPrefix.readCheck` or a call `let` of a member over the call table (`JoinMemberCall`), by
`joinStepCheck_sound` and `JoinMemberCall.check_sound`. -/
theorem joinContractMembersCheck_sound {inline : input.inlineClosure = true}
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers} {P : List (Decl .impure)}
    {calls : BodyModule input.program
      (input.contractCellFunctions links selection false intIds (fun _ => none) [])}
    {table : Name → Option Clight.Function} {module : BodyModule input.program table}
    {signature : ShapeSignature} {memberClaims : Name → ClaimContext}
    {declaration : LetDecl .impure}
    (checked :
      input.joinContractMembersCheck inline P calls module signature shapes memberClaims
          declaration =
        true) :
    JoinCallStep input.program (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
        input.directContext input.function
        (input.contractCellFunctions links selection false intIds (fun _ => none) []) P
        declaration ∨
      JoinDataStep input.program Program.GeneratedMainInlineHeader.identifiers.projection
          declaration ∨
        ScalarPrefix.readCheck declaration = true ∨
          JoinMemberCall input.program input.directContext input.function P table signature
            shapes memberClaims declaration :=
  ((Bool.or_eq_true _ _).mp checked).elim
    (fun rest => ((Bool.or_eq_true _ _).mp rest).elim
      (fun step => (joinStepCheck_sound step).imp id Or.inl) fun read => .inr (.inr (.inl read)))
    fun member => .inr (.inr (.inr (JoinMemberCall.check_sound member)))

/--
**The contract claim of a member of a module of inputs with join points, at the kernel's checks
(claim level 1 under the contract scope).** `CalleeEntryReady.joinContractMembersRefines_linked`
at the module `members.map Input.declaration` of inputs `members` with distinct declaration names
(`nodup`), none an extern of the source model (`notExtern`) and none mapped by the contract map
(`unmapped`, an `Option.isNone` check), whose bodies pass `checkModule` (`shaped`) under a shape
signature `signature` with no result shape for a modeled extern (`results`), so its closed calls
are shaped (`closedCall_callsShaped`); the call table of the members is `moduleFunctions callees`
for inputs `callees` among `members` (`subset`) with contract member claims from the parameter
shapes and claims of their names (`memberRefines`), and no primitive call answers one of their
names (`moduleFunctions_eq_none_of_mem_primNames`); the `let` check is
`joinContractMembersCheck` at the call tables `calls` and `module`
(`joinContractMembersCheck_sound`). For every such input, module, callees, shape signature,
member claims, shape context, claim context, list of links, selection, call tables and body; with
no callees it is the claim of a body that calls no member.
-/
theorem CalleeEntryReady.joinContractMembersDataRefines_linked (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {members : List Input} (nodup : (members.map (·.declaration.name)).Nodup)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (unmapped :
      (members.all fun member =>
        (input.contractCellFunctions links selection false intIds (fun _ => none) []
          member.declaration.name).isNone) = true)
    {callees : List Input} (subset : ∀ callee ∈ callees, callee ∈ members)
    (signature : ShapeSignature) (memberClaims : Name → ClaimContext)
    (results : ∀ name, name ∈ Source.primNames → signature.result name = none)
    (shaped : checkModule (members.map Input.declaration) signature = true)
    (memberRefines :
      ∀ callee ∈ callees, ∃ body, callee.declaration.value = .code body ∧
        HeaderContractMemberCallRefines input.program (signature.locals callee.declaration.name)
          (memberClaims callee.declaration.name) (members.map Input.declaration) callee.function
          callee.declaration body)
    (calls : BodyModule input.program
      (input.contractCellFunctions links selection false intIds (fun _ => none) []))
    (module : BodyModule input.program (moduleFunctions callees))
    (body :
      input.JoinShapedCallsBody shapes
        (input.joinContractMembersCheck inline (members.map Input.declaration) calls module
          signature shapes memberClaims))
    (shapedBody :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith (members.map Input.declaration) signature shapes true
              declaration.fvarId declaration.value)
          (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
          (input.joinContractMembersCheck inline (members.map Input.declaration) calls module
            signature shapes memberClaims)
          [] input.code =
        true)
    (claims : ClaimContext) :
    HeaderContractMemberCallRefines input.program shapes claims (members.map Input.declaration)
      input.function input.declaration input.code :=
  ready.joinContractMembersRefines_linked inline links linked sliced (intIds := intIds)
    (fun _ mem => by
      obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp mem
      exact notExtern member memberMem)
    (fun _ mem => by
      obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp mem
      exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp unmapped member memberMem))
    (closedCall_callsShaped (prims_withPartialApply_literalRefinement _)
      (prims_withPartialApply_boxingRefinement _) (CallsShaped.prim results)
      (checkModule_sound shaped))
    (table := moduleFunctions callees) (memberClaims := memberClaims)
    (fun _ _ found _ _ _ _ primitive => by
      rw [moduleFunctions_eq_none_of_mem_primNames
        (fun callee mem => notExtern callee (subset callee mem))
        (Source.Model.Prim.mem_primNames primitive)] at found
      cases found)
    (fun _ _ found _ mem named => by
      obtain ⟨callee, calleeMem, rfl, rfl⟩ := moduleFunctions_member nodup subset found mem named
      subst named
      exact memberRefines _ calleeMem)
    body shapedBody (fun _ checked => joinContractMembersCheck_sound checked) claims

/- A concrete instance of the module premises: the module of the input alone, with no callees
and the empty call table of members, at the shape signature that gives every name the shape
context `shapes` and no result shape. The names are distinct and not mapped by the contract map
(`contractCellFunctions_declaration`), and the body calls no member. -/
example (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    (notExtern : input.declaration.name ∉ Source.primNames)
    (shaped : checkModule [input.declaration] ⟨fun _ => shapes, fun _ => none⟩ = true)
    (calls : BodyModule input.program
      (input.contractCellFunctions links selection false intIds (fun _ => none) []))
    (body :
      input.JoinShapedCallsBody shapes
        (input.joinContractMembersCheck inline [input.declaration] calls
          (BodyModule.ofTargets (functions := moduleFunctions []) [])
          ⟨fun _ => shapes, fun _ => none⟩ shapes fun _ _ => []))
    (shapedBody :
      JoinBodyReady.checkWith
          (fun declaration => declaration.params.toList.all fun parameter =>
            (shapes parameter.fvarId).isNone)
          (fun declaration =>
            letShapedWith [input.declaration] ⟨fun _ => shapes, fun _ => none⟩ shapes true
              declaration.fvarId declaration.value)
          (constructorShaped shapes) input.directContext input.declaration.type (fun _ => false)
          (input.joinContractMembersCheck inline [input.declaration] calls
            (BodyModule.ofTargets (functions := moduleFunctions []) [])
            ⟨fun _ => shapes, fun _ => none⟩ shapes fun _ _ => [])
          [] input.code =
        true)
    (claims : ClaimContext) :
    HeaderContractMemberCallRefines input.program shapes claims [input.declaration]
      input.function input.declaration input.code :=
  ready.joinContractMembersDataRefines_linked inline links linked sliced (members := [input])
    (List.pairwise_singleton _ _) (fun _ mem => List.mem_singleton.mp mem ▸ notExtern)
    (by simp only [List.all_cons, List.all_nil, Bool.and_true,
      contractCellFunctions_declaration, Option.isNone_none])
    (callees := []) (fun _ mem => absurd mem List.not_mem_nil) _ (fun _ _ => []) (fun _ _ => rfl)
    shaped (fun _ mem => absurd mem List.not_mem_nil) calls _ body shapedBody claims

end Input

end Closing

end CertiLean.EndToEnd
