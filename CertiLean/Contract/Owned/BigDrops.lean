/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Owned.BigCalls

import all Lean.Compiler.LCNF.Basic

/-!
# Owned locals beside big numbers at the premises of the drops route

The claim `OwnedBigCallRefinesAtPrims` of the declaration of an input whose body calls a module
with checked drops, at the premises of the linked drops route
`Closing.Input.CalleeEntryReady.countedDropsModuleCallRefinesOver_linked` and one kernel check of
the body:

* `Runtime.Primitives.closeCalls_withPartialApply`: the closed calls of a module do not depend
  on the arities of the partial applications they start from;
* `BodyProfile.closeCalls`: a profile at the source primitives with the partial applications of a
  module `P` is one at the closed calls of `P` (`Runtime.Primitives.closeCalls`), without the facts
  of the call step;
* `BodyProfile.ownedBig`, `BodyProfile.facts_of_ownedBig`: the test that a profile has the literal
  and decrement facts of `checkOwnedBig_sound`, and those facts;
* `BodyProfile.incrementHeader_of_ownedBig`: the header of the increment declarations of a
  profile that passes `BodyProfile.ownedBig`;
* `Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked`: the claim from the
  headroom `room` (`OwnedBigCallRefinesFromAtPrims room 0`), from the premises of the linked drops
  route and a body that `checkOwnedBigIncOn` accepts with the room `room` for increments of owned
  or borrowed locals, with the tests `BodyModule.closedContractCall`, `BodyModule.ownedBigCall`
  (module calls before their returns at every room left, `BodyModule.ownedCallWithRoom_sound`) and
  `BodyProfile.checkRun` of a call table over the function map of the module;
* `Closing.Input.CalleeEntryReady.countedDropsOwnedBigCallRefines_linked`: the claim
  `OwnedBigCallRefinesAtPrims`, from the same premises and a body that `checkOwnedBig` accepts:
  the instance at the room `0` (`checkOwnedBigOn_eq_incOn`).

All hold for every program.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- The closed calls of `P` over `primitives` with any arities of the partial applications are
the closed calls of `P` over `primitives`: `Primitives.closeCalls` sets them to those of `P`. -/
theorem Primitives.closeCalls_withPartialApply (primitives : Primitives) (globals : GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) :
    (primitives.withPartialApply globals).closeCalls P = primitives.closeCalls P :=
  rfl

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC

variable {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}

/-- A profile at the primitives `primitives` with the partial applications of the module `P` is a
profile at the closed calls of `P` over `primitives` (`Runtime.Primitives.closeCalls`), which have
the same steps except for calls. Keep the non-call facts, but drop `externCalls`, `rowResults`,
and `presentedPrimitive`: their proofs concern the original call step. -/
def BodyProfile.closeCalls {primitives : Runtime.Primitives} {P : List (Decl .impure)}
    (profile :
      BodyProfile program runtime projectionIds runtimeHeader
        (primitives.withPartialApply (GlobalInfo.ofDecls P))) :
    BodyProfile program runtime projectionIds runtimeHeader (primitives.closeCalls P) :=
  { profile with
    boxing := profile.boxing.map fun ⟨facts⟩ => ⟨⟨facts.box, facts.unbox⟩⟩
    decrement := profile.decrement.map fun ⟨facts⟩ => ⟨⟨facts.decrement, facts.delete⟩⟩
    externCalls := none
    presentedPrimitive := none
    rowResults := none }

/-- The test that the profile `profile` has the facts of the premises `literals` and `decrements`
of `checkOwnedBig_sound`: the literal steps and the header of `lean_unsigned_to_nat`, the
reference-count layer, the decrement steps and the header of `lean_dec`. -/
def BodyProfile.ownedBig {primitives : Runtime.Primitives}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives) : Bool :=
  profile.literal.isSome && profile.literalHeader.isSome && profile.counts.isSome &&
    profile.decrement.isSome && profile.decrementHeader.isSome

/-- The facts of a profile that passes `BodyProfile.ownedBig`, in the form of the premises
`literals` (without the emitter context) and `decrements` of `checkOwnedBig_sound`. -/
theorem BodyProfile.facts_of_ownedBig {primitives : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    (checked : profile.ownedBig = true) :
    (CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader)) ∧
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader) := by
  obtain ⟨⟨⟨⟨literal, literalHeader⟩, counts⟩, decrement⟩, decrementHeader⟩ := by
    simpa only [BodyProfile.ownedBig, Bool.and_eq_true] using checked
  exact ⟨⟨(profile.literal.get literal).down, (profile.literalHeader.get literalHeader).down⟩,
    (profile.counts.get counts).down.1, (profile.decrement.get decrement).down,
    (profile.decrementHeader.get decrementHeader).down⟩

/-- The header certificate of the increment declarations of a profile that passes
`BodyProfile.ownedBig` (its `counts`), a part of the premise `increments` of
`checkOwnedBigIncOn_sound_within`. -/
theorem BodyProfile.incrementHeader_of_ownedBig {primitives : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    (checked : profile.ownedBig = true) :
    Nonempty
      (OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader) := by
  obtain ⟨⟨⟨_, counts⟩, _⟩, _⟩ := by
    simpa only [BodyProfile.ownedBig, Bool.and_eq_true] using checked
  exact (profile.counts.get counts).down.2

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

namespace Input

variable {input : Input}

/-- **The claim `OwnedBigCallRefinesFromAtPrims room 0` of an input whose body releases owned
locals beside big numbers and increments owned or borrowed locals, at the premises of the linked
drops route, for all programs.** For an input whose `CalleeEntryReady` holds, with the facts
`body` of its body, and the premises of `CalleeEntryReady.countedDropsModuleCallRefinesOver_linked`
for the members `members` at the base runtime `runtime` with the `lean_is_scalar` layer (`links`,
`linked`, `isScalar`, `sliced`, `callees`, `notExtern`, `lines`, `bodies`, `bigLets`): if at every
entry world and entry heap, for the generated callee `CalleeEntryReady.callee` of the input at
`ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed`, the profile
`profile entry entryHeap` at the source primitives with the partial applications of the module
passes `BodyProfile.ownedBig`, the function of the input passes `globalsAbsent`, and
`checkOwnedBigIncOn` with the room `room` for increments accepts the body from the owned
parameters outside `bigs` and no borrowed local at the tests `BodyModule.closedContractCall` (at
the profile), `BodyModule.ownedBigCall` (at every room left: the calls of the module refine at the
counts `0`, and a call before its return runs from the room left down to `0`) and
`BodyProfile.checkRun` at the headroom left and some witness of `witnesses` with
no run calls (both at the profile at the closed calls of the module, `BodyProfile.closeCalls`) of
the call table `module` (`accepted`), then the declaration of the input has the claim
`OwnedBigCallRefinesFromAtPrims room 0` at the source primitives, the module of the members, the
runtime `runtime` and the ghost `MpzGhost.withWord`: from every caller world with room for `room`
increments (`CountsReady room`). The claim is `ownedBigCallRefinesFromAtPrims_of`; the members
refine as in `countedDropsModuleCallRefinesOver`, with their closed calls by
`moduleCallsRefineOn_of`, and the body by `checkOwnedBigIncOn_sound_within` at the return
readiness of the callee: the run test by `OwnedBigReady.run_of_checkRun`, the call tests by
`BodyModule.ownedCallWithRoom_sound` and `BodyModule.closedContractCall_sound`, the calls of the
contract lets by `CalleeEntryReady.countedModulePrimitivesRefineAt_of` at every headroom, and the
increments by the header of the profile (`BodyProfile.incrementHeader_of_ownedBig`), the LP64
target of the generated function and the tie (`MpzGhost.Framed.keepsIncrementZero`). The input
may or may not be a member. -/
theorem CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection false intIds) callee true []
              [] false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    (bigLets : countedBigLetsModule (members.map Input.declaration) names = true)
    (profile :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        BodyProfile input.program
          (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed) projectionIds
          input.header
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration))))
    (module :
      BodyModule input.program (input.contractModuleFunctions members links selection false intIds))
    {release : Option (PLift (ReleaseFacts input.program projectionIds input.header))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              input.header)))}
    {strict : Bool} {witnesses : List BodyWitness} {bigs : List FVarId} {fuel room : Nat}
    (accepted :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ((profile entry entryHeap).ownedBig && globalsAbsent input.program input.function &&
          checkOwnedBigIncOn input.directContext
            (module.closedContractCall (profile entry entryHeap) (members.map Input.declaration)
              (ready.callee body input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)))
            (fun _ localDeclaration =>
              module.ownedBigCall (profile entry entryHeap).closeCalls
                (members.map Input.declaration) bigs
                (ready.callee body input.program
                  (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed))
                localDeclaration)
            false false
            (fun spare owned borrowed code => witnesses.any fun witness =>
              (profile entry entryHeap).closeCalls.checkRun release decHeader
                (ready.callee body input.program
                  (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed))
                [] [] [] strict 0 witness spare owned borrowed code)
            bigs room fuel
            ((CertiLean.Runtime.ownedArguments
                (input.declaration.params.toList.map (·.borrow))
                (input.declaration.params.toList.map (·.fvarId))).filter
              fun fvarId => !bigs.contains fvarId)
            [] input.code) = true) :
    OwnedBigCallRefinesFromAtPrims room 0 Source.Model.prims (fun _ => runtime) MpzGhost.withWord
      input.program projectionIds (members.map Input.declaration) input.function
      input.declaration bigs input.code := by
  have outside : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames :=
    fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember
  refine ownedBigCallRefinesFromAtPrims_of (certified := input.programCertificate)
    (primitives := Source.Model.prims) (base := fun _ => runtime) (ghostOf := MpzGhost.withWord)
    (projectionIds := projectionIds) (P := members.map Input.declaration)
    (functions := input.contractModuleFunctions members links selection false intIds)
    (declaration := input.declaration) (code := input.code) (function := input.function)
    (bigs := bigs) (headroom := room) (finalHeadroom := 0) MpzGhost.withWord_framed rfl
    fun entry entryHeap => ?_
  have refinement := moduleCallsRefineOn_of (input := input) (primitives := Source.Model.prims)
    (base := fun _ => runtime) (ghostOf := MpzGhost.withWord) (projectionIds := projectionIds)
    (P := members.map Input.declaration)
    (functions := input.contractModuleFunctions members links selection false intIds)
    entry entryHeap
    (fun d member => by
      obtain ⟨callee, declaration_eq, _, mapped, _⟩ := callees entry entryHeap d member
      exact ⟨callee, declaration_eq, mapped⟩)
    ((MpzGhost.withWord_framed entry entryHeap).countedDropsBigBodiesRefineOn
      (entry := entry) rfl (callees entry entryHeap) lines bodies
      (countedBigLetsModule_sound bigLets)
      (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
        mem_countedCallIds found value_eq inModule argument)
      (countedBigArguments_dropsPre _))
    ((ready.countedModulePrimitivesRefineAt notExtern links linked isScalar
      sliced (MpzGhost.withWord_framed entry entryHeap).headed).on.entries
        (primsCall_outside outside))
  let callee :=
    ready.callee body input.program
      (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
  have framed := (MpzGhost.withWord_framed entry entryHeap).headed
  have checks := accepted entry entryHeap
  rw [Bool.and_eq_true, Bool.and_eq_true] at checks
  obtain ⟨⟨facts, absent⟩, run⟩ := checks
  obtain ⟨literals, includes, decrement, decrementHeader⟩ := BodyProfile.facts_of_ownedBig facts
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq]
    rfl
  refine ⟨callee, rfl, rfl, rfl, rfl, ?_⟩
  have checkedRun :
      checkOwnedBigIncOn input.directContext
          (module.closedContractCall (profile entry entryHeap) (members.map Input.declaration)
            callee)
          (fun _ localDeclaration =>
            module.ownedBigCall (profile entry entryHeap).closeCalls
              (members.map Input.declaration) bigs callee localDeclaration)
          false false
          (fun spare owned borrowed code => witnesses.any fun witness =>
            (profile entry entryHeap).closeCalls.checkRun release decHeader callee [] [] [] strict
              0 witness (0 + spare) owned borrowed code)
          bigs room fuel
          ((CertiLean.Runtime.ownedArguments
              (input.declaration.params.toList.map (·.borrow))
              (input.declaration.params.toList.map (·.fvarId))).filter
            fun fvarId => !bigs.contains fvarId)
          [] input.code = true := by
    simpa only [Nat.zero_add] using run
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [directContext_eq]
    exact input.programCertificate.clight.source.envelope.functionSection.directTarget_eq
  have readyAt := checkOwnedBigIncOn_sound_within (certified := input.programCertificate)
    (primitives := Source.Model.prims.closeCalls (members.map Input.declaration))
    (directContext := callee.directContext) (returnType := callee.declaration.type)
    (caller := input.function) (finalHeadroom := 0) (P := members.map Input.declaration)
    (functions := input.contractModuleFunctions members links selection false intIds)
    (extra := MpzTied (MpzGhost.withWord entry entryHeap).headed entry) (bigs := bigs)
    (headroom := 0) (budget := room)
    (contract := module.closedContractCall (profile entry entryHeap) (members.map Input.declaration)
      callee)
    (moduleCall := fun _ localDeclaration =>
      module.ownedBigCall (profile entry entryHeap).closeCalls (members.map Input.declaration) bigs
        callee localDeclaration)
    (boxes := false) (projects := false)
    (run := fun spare owned borrowed code => witnesses.any fun witness =>
      (profile entry entryHeap).closeCalls.checkRun release decHeader callee [] [] [] strict
        0 witness (0 + spare) owned borrowed code)
    (base := Source.Model.prims.call)
    (R := ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type)
    (fun _ _ ready => ready.letDecl_next) (fun _ _ _ _ _ _ ready => ready.decrement_next)
    (fun _ _ _ _ ready _ member => ready.alternative member)
    (fun _ _ _ _ _ _ ready => ready.increment_next)
    (fun _ _ _ _ _ ready runAccepted => by
      obtain ⟨_, _, runChecked⟩ := List.any_eq_true.mp runAccepted
      exact OwnedBigReady.run_of_checkRun rfl input.programCertificate.definitionNamesNodup
        absent ready runChecked)
    (fun spare _ _ _ _ called =>
      module.ownedCallWithRoom_sound (room := spare) refinement
        (fun _ _ callAccepted _ _ holds evaluated =>
          countedBigArguments_of_bigCallArguments callAccepted holds.2 evaluated)
        (Nat.le_refl 0) called)
    (fun _ _ owned borrowed =>
      ready.countedModulePrimitivesRefineAt_of notExtern links linked (isScalar.lift _)
        (ContractLayer.includes_extend _ _) sliced
        (good := fun allocation state memory =>
          (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
            MpzTied (MpzGhost.withWord entry entryHeap).headed entry allocation state memory)
        (fun _ _ _ _ _ relation both preserved =>
          (MpzTied.of_preservesExistingBlocks framed relation both.2
            (BlockAllocation.Extends.refl _) preserved).2)
        fun _ _ _ _ _ _ both relation extension preserved =>
          ⟨both.1, (framed.keeps projectionIds entry).preserve both.2 relation extension
            preserved⟩)
    (fun _ _ contracted =>
      CertiLean.Runtime.Primitives.closeCalls_withPartialApply Source.Model.prims
          (GlobalInfo.ofDecls (members.map Input.declaration)) (members.map Input.declaration) ▸
        module.closedContractCall_sound rfl contracted)
    ⟨⟨_, directContext_eq⟩, literals⟩
    ⟨includes, ⟨decrement.decrement, decrement.delete⟩, decrementHeader⟩
    ⟨MpzGhost.withWord entry entryHeap, fun tied => tied.2⟩ (fun no => nomatch no)
    (fun projected => nomatch projected)
    (fun _ =>
      ⟨BodyProfile.incrementHeader_of_ownedBig facts, directTarget,
        framed.keepsIncrementZero entry⟩)
    (Nat.le_refl room) callee.returnTypesReady checkedRun
  rwa [Nat.zero_add] at readyAt

/-- **The claim `OwnedBigCallRefinesAtPrims` of an input whose body releases owned locals beside
big numbers and calls a module with checked drops, at the premises of the linked drops route, for
all programs.** For an input whose `CalleeEntryReady` holds, with the facts `body` of its body,
and the premises of `CalleeEntryReady.countedDropsModuleCallRefinesOver_linked` for the members
`members` at the base runtime `runtime` with the `lean_is_scalar` layer (`links`, `linked`,
`isScalar`, `sliced`, `callees`, `notExtern`, `lines`, `bodies`, `bigLets`): if at every entry world
and entry heap, for the generated callee `CalleeEntryReady.callee` of the input at
`ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed`, the profile
`profile entry entryHeap` at the source primitives with the partial applications of the module
passes `BodyProfile.ownedBig`, the function of the input passes `globalsAbsent`, and
`checkOwnedBig` accepts the body from the owned parameters outside `bigs` and no borrowed local at
the tests `BodyModule.closedContractCall` (at the profile), `BodyModule.ownedBigCall` and
`BodyProfile.checkRun` at some witness of `witnesses` with no run calls (both at the profile at the
closed calls of the module, `BodyProfile.closeCalls`) of the call table `module` (`accepted`),
then the declaration of the input has the claim `OwnedBigCallRefinesAtPrims` at the source
primitives, the module of the members, the runtime `runtime` and the ghost `MpzGhost.withWord`.
It is `CalleeEntryReady.countedDropsOwnedBigCallRefinesFrom_linked` at the room `0`, where
`checkOwnedBig` is `checkOwnedBigIncOn` with no room for increments (`checkOwnedBigOn_eq_incOn`).
The input may or may not be a member. -/
theorem CalleeEntryReady.countedDropsOwnedBigCallRefines_linked (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            CalleeBodyReadyWith input.programCertificate input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleFunctions members links selection false intIds) callee true []
              [] false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {names : List Name}
    (bodies :
      ∀ d ∈ members.map Input.declaration, d.name ∈ names → ∀ code, d.value = .code code →
        bigResultBody (members.map Input.declaration) names code = true)
    (bigLets : countedBigLetsModule (members.map Input.declaration) names = true)
    (profile :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        BodyProfile input.program
          (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed) projectionIds
          input.header
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration))))
    (module :
      BodyModule input.program (input.contractModuleFunctions members links selection false intIds))
    {release : Option (PLift (ReleaseFacts input.program projectionIds input.header))}
    {decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              input.header)))}
    {strict : Bool} {witnesses : List BodyWitness} {bigs : List FVarId} {fuel : Nat}
    (accepted :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ((profile entry entryHeap).ownedBig && globalsAbsent input.program input.function &&
          checkOwnedBig input.directContext
            (module.closedContractCall (profile entry entryHeap) (members.map Input.declaration)
              (ready.callee body input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)))
            (module.ownedBigCall (profile entry entryHeap).closeCalls
              (members.map Input.declaration) bigs
              (ready.callee body input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)))
            (fun owned borrowed code => witnesses.any fun witness =>
              (profile entry entryHeap).closeCalls.checkRun release decHeader
                (ready.callee body input.program
                  (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed))
                [] [] [] strict 0 witness 0 owned borrowed code)
            bigs fuel
            ((CertiLean.Runtime.ownedArguments
                (input.declaration.params.toList.map (·.borrow))
                (input.declaration.params.toList.map (·.fvarId))).filter
              fun fvarId => !bigs.contains fvarId)
            [] input.code) = true) :
    OwnedBigCallRefinesAtPrims Source.Model.prims (fun _ => runtime) MpzGhost.withWord
      input.program projectionIds (members.map Input.declaration) input.function
      input.declaration bigs input.code :=
  countedDropsOwnedBigCallRefinesFrom_linked ready body links linked isScalar sliced callees
    notExtern lines bodies bigLets profile module (release := release) (decHeader := decHeader)
    (strict := strict) (witnesses := witnesses) (fuel := fuel) (room := 0)
    fun entry entryHeap => by
      rw [← checkOwnedBigOn_eq_incOn]
      exact accepted entry entryHeap

end Input

end Closing

end CertiLean.EndToEnd
