/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Covered.JoinsMembers
public import CertiLean.EndToEnd.Closing.Covered.Jumps

/-!
# The covered claim of a body that jumps to its join points and calls the members of its module

* `Closing.Input.coveredJumpsMembersPresentRefines`: for an input evaluated with the inline-closure
  header, at the premises `Closing.Input.MembersReadyAt` of a module of members whose bodies pass
  the covered check, whose body passes `checkShapedJumpsOnAt boxes false resetCalls resetEntry`
  (user join points, jumps to them, and reset blocks whose reuse and delete bodies jump to them,
  with tagged box `let`s when `boxes = true`, and no scalar field read) with the call check
  `BodyModule.coveredCallAt` of the call table: the declaration of the input has the claim
  `CoveredScalarJoinsPresentEntryRefines` in the module of the input's and the members'
  declarations, from the arguments its C function takes.
* `Closing.Input.coveredJumpsMembersRefines`: the claim `CoveredScalarJoinsEntryRefines` at the
  premises `Closing.Input.MembersReady`, without a void parameter.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace Closing.Input

/--
**A body that jumps to its join points and calls the members of its module has the covered claim
from the arguments its C function takes, for all programs.** For an input evaluated with the
inline-closure header (`inline`), at the premises `facts` (`MembersReadyAt`: a profile, a call table
over the functions of the members `members`, costs, the members' generated callees whose bodies
pass `checkCoveredBody`, the line readiness and unboxed entry of the input, and the names), whose
body passes `checkShapedJumpsOnAt boxes false resetCalls resetEntry` with the call check
`BodyModule.coveredCallAt` of the call table at the emitter context and the function of the input,
at its owned parameters, the owned tables `ownedAt` and headrooms `roomAt` of its join points, no
selected arm and no enclosing join point, within `budget` (`checked`): the declaration of the input
has the claim `CoveredScalarJoinsPresentEntryRefines` at its function, cost `budget`, the shapes
`layoutsOf` and the field layouts `fieldLayoutsOf` in the module of the input's and the members'
declarations. The covered module and its call check come from `coveredMembersModuleAt`, and
`coveredJumpsModuleRefines` at the joined callee of the input gives the claim; the check reads no
scalar field (`scalarReads = false`), so the members may have signatures.
-/
theorem coveredJumpsMembersPresentRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (facts : input.MembersReadyAt inline members)
    {boxes resetCalls resetEntry : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes false resetCalls resetEntry input.directContext
        (facts.module.coveredCallAt facts.callProfile (members.map Input.declaration)
          input.directContext input.function facts.costs) ownedAt roomAt 0 shaped fieldLayoutsOf
        true [] fuel budget layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] input.code = true) :
    CoveredScalarJoinsPresentEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf fieldLayoutsOf := by
  haveI := input.sameInput_headerProgram inline
  obtain ⟨signatures, covered, calls⟩ := input.coveredMembersModuleAt inline facts.callProfile
    facts.module facts.costs facts.callees facts.ready facts.notExtern facts.nodup facts.distinct
  let callee := facts.ready.joinedCallee (input.headerProgram inline) (input.headerRuntime inline)
  exact input.coveredJumpsModuleRefines (scalarReads := false) inline covered
    (by rw [List.map_cons, List.map_map]; exact facts.nodup) callee rfl (List.mem_cons_self ..)
    (callee.sectionMember input.declaration_mem rfl)
    (fun boxed => Nat.not_lt.mpr (of_decide_eq_true facts.unboxed) boxed.1) nofun calls checked
    (facts.notExtern input (List.mem_cons_self ..))

/--
**A body that jumps to its join points and calls the members of its module has the covered claim,
for all programs.** As `coveredJumpsMembersPresentRefines`, at the premises `facts`
(`MembersReady`, whose parameters are not void): the declaration of the input has the claim
`CoveredScalarJoinsEntryRefines` at its function, cost `budget`, the shapes `layoutsOf` and the
field layouts `fieldLayoutsOf` in the module of the input's and the members' declarations
(`coveredScalarJoinsEntryRefines_of_present`).
-/
theorem coveredJumpsMembersRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input} (facts : input.MembersReady inline members)
    {boxes resetCalls resetEntry : Bool} {fuel budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {ownedAt : FVarId → List FVarId} {roomAt : FVarId → Nat}
    (checked :
      checkShapedJumpsOnAt boxes false resetCalls resetEntry input.directContext
        (facts.module.coveredCallAt facts.callProfile (members.map Input.declaration)
          input.directContext input.function facts.costs) ownedAt roomAt 0 shaped fieldLayoutsOf
        true [] fuel budget layoutsOf
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId))) [] input.code = true) :
    CoveredScalarJoinsEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget layoutsOf fieldLayoutsOf :=
  coveredScalarJoinsEntryRefines_of_present (nonvoid_of_nonvoidCheck facts.nonvoid)
    (input.coveredJumpsMembersPresentRefines inline facts.toMembersReadyAt checked)

end Closing.Input

end CertiLean.EndToEnd
