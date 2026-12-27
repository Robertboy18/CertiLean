/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Scalar.Member
public import CertiLean.EndToEnd.Closing.Scalar.PrefixKeep
public import CertiLean.Simulation.Concrete.Body.Scalar.HeapMember

/-!
# Callees with a prefix of join points and field reads that call members

`Closing.Input.CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees`: a callee with a prefix
of join points and field reads whose call `let`s call header-row functions, conversions and other
members of the module (`callees`), each of which refines its body from and to `ScalarHeapReady`
(`MemberCallRefines ScalarHeapReady`), refines its own body from and to `ScalarHeapReady`. The calls
of the module refine over the function map `moduleLinkedFunctions callees links`: the callees by
their claims (`MemberCallRefinesWith.callsRefineAt`, as no modeled extern answers them and the
function of a name is that of the callee with the declaration of that name,
`moduleFunctions_member`), the links by `Input.closedCallsRefineAt_links` (`CallsRefineAt.or`).
With no callee it is `CalleeEntryReady.scalarPrefixMemberCallRefines` over the links.

So the members of a module whose calls form no cycle get their claims in callee-first order, each
from those of the members it calls. The result holds for every input, caller, module of members,
list of callees, list of links and body.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap (ShapeContext ClaimContext)

namespace Closing

namespace Input

variable {input : Input}

/--
**The member claim of a callee with a prefix of join points and field reads that calls members.**
Let `input` be an input with the premises of `CalleeEntryReady.scalarPrefixMemberCallRefines` for
a caller `caller` of the same header program (`sameProgram`), at the module of `members`, inputs
with distinct declaration names (`nodup`), none named by a modeled extern (`notExtern`), and the
function map `moduleLinkedFunctions callees links` of some members `callees` (`subset`) and a list
`links` of header-row and conversion links (`linked`): the call `let`s of its body are
`JoinCallStep`s over that map (`extraSound`). If every callee refines its body from and to
`ScalarHeapReady` at the shape context without shapes and the claim context without claims
(`calleeRefines`), then the Clight function of `input` refines its body from and to
`ScalarHeapReady` over the header program and runtime of the caller, at every shape context
`shapes` and claim context `claims`. For every input, caller, module, list of callees, list of
links and body.
-/
theorem CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees (ready : input.CalleeEntryReady)
    (inline : input.inlineClosure = true) {caller : Input}
    (callerInline : caller.inlineClosure = true)
    (sameProgram : input.headerProgram inline = caller.headerProgram callerInline)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    (nodup : (members.map (·.declaration.name)).Nodup)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {callees : List Input} (subset : ∀ callee ∈ callees, callee ∈ members)
    (calleeRefines :
      ∀ callee ∈ callees, ∃ body, callee.declaration.value = .code body ∧
        MemberCallRefines ScalarHeapReady (input.headerProgram inline)
          (input.headerRuntime inline) Program.GeneratedMainInlineHeader.identifiers.projection
          Source.Model.prims (fun _ => none) (fun _ => []) (members.map Input.declaration)
          callee.function callee.declaration body)
    {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        input.directContext input.function (moduleLinkedFunctions callees links)
        (members.map Input.declaration) declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false) extraCheck
        [] input.code = true)
    (shapes : ShapeContext) (claims : ClaimContext) :
    MemberCallRefines ScalarHeapReady (caller.headerProgram callerInline)
      (caller.headerRuntime callerInline) Program.GeneratedMainInlineHeader.identifiers.projection
      Source.Model.prims shapes claims (members.map Input.declaration) input.function
      input.declaration input.code := by
  have calls :
      CallsRefineAt ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
        (moduleLinkedFunctions callees links)
        (Source.Model.prims.closeCalls (members.map Input.declaration)).call := by
    rw [moduleLinkedFunctions_eq_or]
    refine CallsRefineAt.or (MemberCallRefinesWith.callsRefineAt ?_ ?_)
      (input.closedCallsRefineAt_links inline ?_ linked)
    · intro _ _ found _ _ _ _ primitive
      rw [moduleFunctions_eq_none_of_mem_primNames
        (fun callee mem => notExtern callee (subset callee mem))
        (Source.Model.Prim.mem_primNames primitive)] at found
      cases found
    · intro _ _ found _ mem named
      obtain ⟨callee, calleeMem, rfl, rfl⟩ := moduleFunctions_member nodup subset found mem named
      exact calleeRefines callee calleeMem
    · intro d mem
      obtain ⟨member, memberMem, rfl⟩ := List.mem_map.mp mem
      exact notExtern member memberMem
  exact ready.scalarPrefixMemberCallRefines inline callerInline sameProgram calls extraSound body
    prefixBody shapes claims

/- With no callee, `CalleeEntryReady.scalarPrefixMemberCallRefines_of_callees` is the member claim
over the links alone: `moduleLinkedFunctions [] links` is their lookup. -/
example (ready : input.CalleeEntryReady) (inline : input.inlineClosure = true)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {extraCheck : LetDecl .impure → Bool}
    (extraSound : ∀ declaration, extraCheck declaration = true →
      JoinCallStep (input.headerProgram inline)
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        input.directContext input.function (moduleLinkedFunctions [] links) [input.declaration]
        declaration)
    (body : input.ScalarPrefixBody extraCheck (lineArity input.directContext))
    (prefixBody :
      ScalarPrefix.check input.directContext input.declaration.type (fun _ => false) extraCheck
        [] input.code = true) :
    MemberCallRefines ScalarHeapReady (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection Source.Model.prims (fun _ => none)
      (fun _ => []) [input.declaration] input.function input.declaration input.code :=
  ready.scalarPrefixMemberCallRefines_of_callees (members := [input]) inline inline rfl linked
    (by simp)
    (fun _ member => (List.mem_singleton.mp member) ▸ ready.notExtern)
    (fun _ member => by simp at member) (fun _ member => by simp at member) extraSound body
    prefixBody _ _

end Input

end Closing

end CertiLean.EndToEnd
