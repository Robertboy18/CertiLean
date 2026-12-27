/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Owned.BigDrops

import all Lean.Compiler.LCNF.Basic

/-!
# Members that release owned locals beside big numbers

The claim `OwnedBigCallRefinesAtPrims` of an input whose body passes owned locals to members of
its module that release them, at the premises of the linked drops route and kernel checks of the
bodies of those members (the owners) and of the input:

* `returnRun`: the run test of the returns, `return x`;
* `callsAvoidOwners`, `callsAvoidOwners_sound`: the test that the members outside a list `owners`
  call no member of `owners` in their counted `let`s, and the names it gives outside `owners`;
* `BodyModule.ownedBigMember`: the test of the body of a member of `owners`, `checkOwnedBigOn`
  from its owned parameters outside its big numbers at the tests `BodyModule.closedContractCall` and
  `BodyModule.ownedCallWith` at the arguments of `ownedCallArguments`, the boxed scalars and field
  projections of the profile and the run test `returnRun`;
* `BodyModule.ownedBigMember_sound`: a body that the test accepts is `OwnedBigReadyWith` at the run
  class of the returns, under every call relation within the closed calls of the module whose calls
  of `ownedBigDropsArguments` refine: the premise `owned` of
  `MpzGhost.Framed.ownedBigDropsBodiesRefineOn`;
* `Closing.Input.CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked`: the claim, from the
  premises of the linked drops route, a list of owners whose members pass
  `BodyModule.ownedBigMember`, and a body of the input that `checkOwnedBigOn` accepts at the calls
  of `ownedCallArguments`, with field projections when the profile has the projection header;
* `Closing.Input.CalleeEntryReady.ownersOwnedBigCallRefines_linked`: the same claim at a body that
  `checkOwnedBigWith` accepts, with no field projections;
* `Closing.Input.LineCalleeReady.checkedCallee`: the generated callee of a member on the line route
  at a test it passes, the premise `ownersChecked` of that claim at one member.

All hold for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/-- The run test of the returns: `return x` of a local `x`, on any owned and borrowed locals. -/
def returnRun (_owned _borrowed : List FVarId) : Code .impure → Bool
  | .return _ => true
  | _ => false

/-- `callsAvoidOwners P owners`: every declaration of `P` whose name is not in `owners` has no
counted `let` (`ContractLine.countedLets`) of a full application of a name of `owners`. -/
def callsAvoidOwners (P : List (Decl .impure)) (owners : List Name) : Bool :=
  P.all fun d =>
    owners.any (fun owner => decide (owner = d.name)) ||
      match d.value with
      | .code code =>
          (ContractLine.countedLets code).all fun declaration =>
            match declaration.value with
            | .fap name _ => !owners.any fun owner => decide (owner = name)
            | _ => true
      | .extern _ => true

/-- **The members outside the owners call none of them.** When `callsAvoidOwners P owners` holds, a
counted `let` of a full application of `name` in the body of a declaration of `P` outside
`owners` has `name` outside `owners`. -/
theorem callsAvoidOwners_sound {P : List (Decl .impure)} {owners : List Name}
    (avoid : callsAvoidOwners P owners = true) {d : Decl .impure} (member : d ∈ P)
    (outside : d.name ∉ owners) {code : Code .impure} (value : d.value = .code code)
    {declaration : LetDecl .impure} (found : declaration ∈ ContractLine.countedLets code)
    {name : Name} {arguments : Array (Arg .impure)}
    (value_eq : declaration.value = .fap name arguments) : name ∉ owners := by
  have atDeclaration := List.all_eq_true.mp avoid d member
  simp only [value, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at atDeclaration
  rcases atDeclaration with ⟨owner, named, rfl⟩ | lets
  · exact absurd named outside
  · have atLet := List.all_eq_true.mp lets declaration found
    simp only [value_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
      decide_eq_true_eq] at atLet
    exact fun named => atLet name named rfl

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}

/-- `module.ownedBigMember profile P owners bigsOf fuel callee`: the profile passes
`BodyProfile.ownedBig`, and within `fuel` steps `checkOwnedBigOn` accepts the body of `callee`
from its owned parameters outside `bigsOf` at its name and no borrowed local, at the big numbers of
`bigsOf` at its name, the tests `BodyModule.closedContractCall` and `BodyModule.ownedCallWith` at
the arguments of `ownedCallArguments P owners bigsOf`, the boxed scalars when the profile has the
header of `lean_box`, the field projections when it has the projection header, the emitted program
and the composites, and the run test of the returns (`returnRun`). -/
def BodyModule.ownedBigMember
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure)) (owners : List Name)
    (bigsOf : Name → List FVarId) (fuel : Nat) (callee : GeneratedCallee program runtime) :
    Bool :=
  profile.ownedBig &&
    checkOwnedBigOn callee.directContext (module.closedContractCall profile P callee)
      (fun owned => module.ownedCallWith profile P
        (ownedCallArguments P owners bigsOf (bigsOf callee.declaration.name) owned) callee)
      profile.boxHeader.isSome
      (profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
        profile.composites.isSome)
      returnRun (bigsOf callee.declaration.name) fuel
      ((CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))).filter
        fun fvarId => !(bigsOf callee.declaration.name).contains fvarId)
      [] callee.code

/-- **The body of a member of the owners that passes its test is `OwnedBigReadyWith` at the
returns.** For a callee emitted in the context of `resolved` (`baseContext_eq`) at primitives whose
calls are the source model's (`model`), whose typed calls of `primitives` refine under the counts at
the fact of the owned locals beside the big numbers of `bigsOf` at its name and an invariant `extra`
(`calls`) that ties a headed ghost (`ties`): if `BodyModule.ownedBigMember` accepts it, then under
every call relation `R` within the closed calls of `P` (`closed`) whose calls of
`ownedBigDropsArguments P owners bigsOf` refine under the counts and `extra` (`refined`), its body
is `OwnedBigReadyWith` at the primitives with the calls of `R`, the headroom `0` and the run class
of the returns (`OwnedBigReady.ReturnRun`), from its owned parameters outside `bigsOf` at its name
and no borrowed local. `checkOwnedBigOn_sound_within` at `ReturnTypeReadiness.CodeReady`: the
module calls by `BodyModule.ownedCallWith_sound` and `ownedBigDropsArguments_of_ownedCallArguments`,
the contract lets by `BodyModule.closedContractCall_sound` and `ContractLet.ofCalls`, the literal
and decrement facts by `BodyProfile.facts_of_ownedBig`, and the returns by
`ReturnTypeReadiness.CodeReady.returned`. It holds for every program. -/
theorem BodyModule.ownedBigMember_sound
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)} {owners : List Name}
    {bigsOf : Name → List FVarId} {fuel : Nat} {callee : GeneratedCallee program runtime}
    (model : primitives.call = Source.Model.prims.call)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (calls : ∀ owned borrowed, CallsRefineAt (WithCounts 0 fun allocation state memory =>
        (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧
            state.DropsBig (bigsOf callee.declaration.name)) ∧
          extra allocation state memory)
      program runtime projectionIds P functions primitives.call)
    (ties :
      ∃ ghost : MpzGhost,
        ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
          {memory : Memory.State},
          extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        (primitives.closeCalls P).call name arguments state finalState result)
    (refined :
      CallsRefineOn (ownedBigDropsArguments P owners bigsOf) (WithCounts 0 extra) program runtime
        projectionIds P functions R)
    (checked : module.ownedBigMember profile P owners bigsOf fuel callee = true) :
    OwnedBigReadyWith certified program runtime projectionIds { primitives with call := R }
      callee.directContext callee.declaration.type callee.lowered.function 0 P functions extra
      (bigsOf callee.declaration.name)
      (OwnedBigReady.ReturnRun callee.directContext callee.declaration.type 0) 0
      ((CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))).filter
        fun fvarId => !(bigsOf callee.declaration.name).contains fvarId)
      [] callee.code := by
  rw [BodyModule.ownedBigMember, Bool.and_eq_true] at checked
  obtain ⟨facts, body⟩ := checked
  obtain ⟨⟨literal, literalHeader⟩, includes, decrement, decrementHeader⟩ :=
    BodyProfile.facts_of_ownedBig facts
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  exact checkOwnedBigOn_sound_within (certified := certified)
    (primitives := { primitives with call := R }) (caller := callee.lowered.function)
    (extra := extra) (bigs := bigsOf callee.declaration.name)
    (Run := OwnedBigReady.ReturnRun callee.directContext callee.declaration.type 0)
    (contract := module.closedContractCall profile P callee)
    (moduleCall := fun owned => module.ownedCallWith profile P
      (ownedCallArguments P owners bigsOf (bigsOf callee.declaration.name) owned) callee)
    (boxes := profile.boxHeader.isSome)
    (projects := profile.projectionHeader.isSome && profile.emittedProgram.isSome &&
      profile.composites.isSome) (run := returnRun)
    (R := ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type)
    (fun _ _ ready => ready.letDecl_next) (fun _ _ _ _ _ _ ready => ready.decrement_next)
    (fun _ _ _ _ ready _ member => ready.alternative member)
    (fun _ _ code ready accepted => by
      cases code with
      | «return» fvarId => exact .run ⟨fvarId, rfl, ready.returned, Nat.le_refl 0⟩
      | _ => cases accepted)
    (fun _ _ _ accepted =>
      BodyModule.ownedCallWith_sound refined
        (fun _ _ argumentsChecked _ _ holds evaluated =>
          ownedBigDropsArguments_of_ownedCallArguments argumentsChecked holds.1 holds.2 evaluated)
        (Nat.le_refl 0) accepted)
    calls
    (fun _ _ contracted => by
      obtain ⟨call, contained⟩ := module.closedContractCall_sound model contracted
      exact ⟨call.ofCalls fun _ _ _ _ called => closed _ _ _ _ _ called,
        fun _ _ _ _ called => contained _ _ _ _ (closed _ _ _ _ _ called)⟩)
    ⟨⟨_, directContext_eq⟩, literal, literalHeader⟩
    ⟨includes, ⟨decrement.decrement, decrement.delete⟩, decrementHeader⟩ ties
    (fun boxed => (profile.boxHeader.get boxed).down)
    (fun projected => by
      obtain ⟨⟨projection, emitted⟩, composites⟩ := by
        simpa only [Bool.and_eq_true] using projected
      exact ⟨(profile.projectionHeader.get projection).down,
        ⟨(profile.emittedProgram.get emitted).down⟩, (profile.composites.get composites).down⟩)
    callee.returnTypesReady body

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

/-- **The claim `OwnedBigCallRefinesAtPrims` of an input whose body passes owned locals to members
that release them, at the premises of the linked drops route, for all programs.** For an input
whose `CalleeEntryReady` holds, with the facts `body` of its body, the premises of
`CalleeEntryReady.countedDropsOwnedBigCallRefines_linked` up to `bigLets` (those of the linked
drops route), a profile and a call table, and a list `owners` of members such that the members
outside `owners` call no member of `owners` (`avoid`, `callsAvoidOwners`), each member of
`owners` has parameters with distinct names (`distinct`) and, at every entry world and entry heap,
a generated callee emitted in the context of the input with its function in the function map
whose body `BodyModule.ownedBigMember` accepts at the big numbers of `bigsOf` and the fuel
`memberFuel` (`ownersChecked`): if at every entry world and entry heap the profile passes
`BodyProfile.ownedBig`, the function of the input passes `globalsAbsent`, and `checkOwnedBigOn`
accepts the body from the owned parameters outside `bigs` and no borrowed local at the tests
`BodyModule.closedContractCall`, `BodyModule.ownedCallWith` at the arguments of
`ownedCallArguments P owners bigsOf bigs`, the boxed scalars when the profile has the header of
`lean_box`, the field projections when it has the projection header, the emitted program and the
composites, and `BodyProfile.checkRun` at some witness of `witnesses` with no run calls at the
profile at the closed calls of the module (`accepted`), then the declaration of the input has the
claim `OwnedBigCallRefinesAtPrims` at the source primitives, the module of the members, the runtime
`runtime` and the ghost `MpzGhost.withWord`. The members refine from the calls of
`ownedBigDropsArguments P owners bigsOf` by `MpzGhost.Framed.ownedBigDropsBodiesRefineOn`: the
owners by `BodyModule.ownedBigMember_sound`, the others as in `countedDropsBigBodiesRefineOn`,
whose calls are of names outside `owners` (`callsAvoidOwners_sound`); the body by
`countedDropsOwnedBigCallRefinesAt_of` with `checkOwnedBigOn_sound_checkRun`. The input may or
may not be a member or in `owners`. -/
theorem CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked (ready : input.CalleeEntryReady)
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
    {owners : List Name}
    (avoid : callsAvoidOwners (members.map Input.declaration) owners = true)
    (distinct :
      ∀ d ∈ members.map Input.declaration, d.name ∈ owners →
        (d.params.toList.map (·.fvarId.name)).Nodup)
    {bigsOf : Name → List FVarId} {memberFuel : Nat}
    (ownersChecked :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration, d.name ∈ owners →
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            module.ownedBigMember (profile entry entryHeap) (members.map Input.declaration) owners
              bigsOf memberFuel callee = true)
    (accepted :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ((profile entry entryHeap).ownedBig && globalsAbsent input.program input.function &&
          checkOwnedBigOn input.directContext
            (module.closedContractCall (profile entry entryHeap) (members.map Input.declaration)
              (ready.callee body input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)))
            (fun owned => module.ownedCallWith (profile entry entryHeap)
              (members.map Input.declaration)
              (ownedCallArguments (members.map Input.declaration) owners bigsOf bigs owned)
              (ready.callee body input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)))
            (profile entry entryHeap).boxHeader.isSome
            ((profile entry entryHeap).projectionHeader.isSome &&
              (profile entry entryHeap).emittedProgram.isSome &&
              (profile entry entryHeap).composites.isSome)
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
      input.declaration bigs input.code := by
  have outside : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames :=
    fun _ found => by
      obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
      exact notExtern entry entryMember
  have free :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        CertiLean.DelFree code :=
    fun d member code value => ContractLine.checkCountedWith_delFree (lines d member code value)
  have callsAt :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
        (bigs owned borrowed : List FVarId),
        CallsRefineAt (WithCounts 0 fun allocation state memory =>
            (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧ state.DropsBig bigs) ∧
              MpzTied (MpzGhost.withWord entry entryHeap).headed entry allocation state memory)
          input.program (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
          projectionIds (members.map Input.declaration)
          (input.contractModuleFunctions members links selection false intIds)
          Source.Model.prims.call :=
    fun entry entryHeap bigs owned borrowed =>
      have framed := (MpzGhost.withWord_framed entry entryHeap).headed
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
            preserved⟩
  refine countedDropsOwnedBigCallRefinesAt_of (primitives := Source.Model.prims)
    (base := fun _ => runtime) (ghostOf := MpzGhost.withWord) (projectionIds := projectionIds)
    (P := members.map Input.declaration)
    (functions := input.contractModuleFunctions members links selection false intIds)
    (pre := ownedBigDropsArguments (members.map Input.declaration) owners bigsOf)
    (declaration := input.declaration) (code := input.code) (function := input.function)
    (bigs := bigs) MpzGhost.withWord_framed
    (fun entry entryHeap d member => by
      obtain ⟨callee, declaration_eq, _, mapped, _⟩ := callees entry entryHeap d member
      exact ⟨callee, declaration_eq, mapped⟩)
    (fun entry entryHeap =>
      (MpzGhost.withWord_framed entry entryHeap).ownedBigDropsBodiesRefineOn
        (certified := input.programCertificate) (program := input.program)
        (runtime := ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
        (projectionIds := projectionIds) (P := members.map Input.declaration)
        (primitives :=
          Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
        (functions := input.contractModuleFunctions members links selection false intIds)
        (entry := entry) (names := owners) (drops := drops) (checked := checked)
        (excluded := excluded) (ids := countedCallIds (members.map Input.declaration))
        (pre := ownedBigDropsArguments (members.map Input.declaration) owners bigsOf)
        (bigsOf := bigsOf) rfl
        (fun d member => by
          obtain ⟨callee, declaration_eq, baseContext_eq, mapped, bodyReady⟩ :=
            callees entry entryHeap d member
          exact ⟨callee, declaration_eq, baseContext_eq, mapped, fun _ => bodyReady⟩)
        (fun d member _ code value => lines d member code value) free
        (Source.Model.prims_keepsBig.withPartialApply _)
        (fun R closed d member _ =>
          bigLets_of_results rfl
            (fun _ _ _ _ _ step bounded _ heap => Source.Model.Prim.bigAt step bounded heap)
            (Source.Model.prims_keepsBig.withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration))).call
            (Source.Model.prims_keepsBig.withPartialApply _) free bodies
            (countedBigLetsModule_sound bigLets)
            (fun _ _ _ _ _ found _ _ value_eq _ inModule _ argument =>
              mem_countedCallIds found value_eq inModule argument)
            R closed d member)
        (fun d member unowned code value declaration found name arguments value_eq _ _ _ holds
            evaluated =>
          ⟨fun named =>
            absurd named (callsAvoidOwners_sound avoid member unowned value found value_eq),
            fun _ =>
              (countedBigArguments_dropsPre (members.map Input.declaration)).calls d member code
                value declaration found name arguments value_eq holds evaluated⟩)
        (fun d member unowned code value _ _ held =>
          (countedBigArguments_dropsPre (members.map Input.declaration)).big d member code value
            (held.2 unowned))
        (fun _ _ named _ _ held => held.1 named) distinct
        (fun d member named => by
          obtain ⟨callee, rfl, baseContext_eq, mapped, memberChecked⟩ :=
            ownersChecked entry entryHeap d member named
          exact ⟨callee, rfl, baseContext_eq, mapped, fun R closed refined =>
            BodyModule.ownedBigMember_sound (certified := input.programCertificate)
              (primitives :=
                Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
              (profile := profile entry entryHeap) (module := module) (callee := callee) rfl
              baseContext_eq (callsAt entry entryHeap _)
              ⟨MpzGhost.withWord entry entryHeap, fun tied => tied.2⟩ closed refined
              memberChecked⟩))
    (fun entry entryHeap => (ready.countedModulePrimitivesRefineAt notExtern links linked isScalar
      sliced (MpzGhost.withWord_framed entry entryHeap).headed).on.entries
        (primsCall_outside outside))
    fun entry entryHeap refinement => ?_
  let callee :=
    ready.callee body input.program
      (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)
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
  exact checkOwnedBigOn_sound_checkRun (certified := input.programCertificate)
    (primitives := Source.Model.prims.closeCalls (members.map Input.declaration)) (callee := callee)
    (caller := input.function) (finalHeadroom := 0) (P := members.map Input.declaration)
    (functions := input.contractModuleFunctions members links selection false intIds)
    (extra := MpzTied (MpzGhost.withWord entry entryHeap).headed entry) (bigs := bigs)
    (headroom := 0)
    (contract := module.closedContractCall (profile entry entryHeap) (members.map Input.declaration)
      callee)
    (moduleCall := fun owned => module.ownedCallWith (profile entry entryHeap)
      (members.map Input.declaration)
      (ownedCallArguments (members.map Input.declaration) owners bigsOf bigs owned) callee)
    (boxes := (profile entry entryHeap).boxHeader.isSome)
    (projects := (profile entry entryHeap).projectionHeader.isSome &&
      (profile entry entryHeap).emittedProgram.isSome &&
      (profile entry entryHeap).composites.isSome)
    (profile := (profile entry entryHeap).closeCalls) (release := release) (decHeader := decHeader)
    (runCalls := []) (strict := strict) (witnesses := witnesses) (base := Source.Model.prims.call)
    (fuel := fuel) (borrowed := []) (code := input.code)
    rfl input.programCertificate.definitionNamesNodup absent
    (fun _ _ _ called =>
      BodyModule.ownedCallWith_sound refinement
        (fun _ _ argumentsChecked _ _ holds evaluated =>
          ownedBigDropsArguments_of_ownedCallArguments argumentsChecked holds.1 holds.2 evaluated)
        (Nat.le_refl 0) called)
    (fun owned borrowed => callsAt entry entryHeap bigs owned borrowed)
    (fun _ _ contracted =>
      CertiLean.Runtime.Primitives.closeCalls_withPartialApply Source.Model.prims
          (GlobalInfo.ofDecls (members.map Input.declaration)) (members.map Input.declaration) ▸
        module.closedContractCall_sound rfl contracted)
    ⟨⟨_, directContext_eq⟩, literals⟩
    ⟨includes, ⟨decrement.decrement, decrement.delete⟩, decrementHeader⟩
    ⟨MpzGhost.withWord entry entryHeap, fun tied => tied.2⟩
    (fun boxed => ((profile entry entryHeap).boxHeader.get boxed).down)
    (fun projected => by
      obtain ⟨⟨projection, emitted⟩, composites⟩ := by
        simpa only [Bool.and_eq_true] using projected
      exact ⟨((profile entry entryHeap).projectionHeader.get projection).down,
        ⟨((profile entry entryHeap).emittedProgram.get emitted).down⟩,
        ((profile entry entryHeap).composites.get composites).down⟩)
    callee.returnTypesReady run

/-- **The owned-big claim of a module whose members pass owned locals to members that release them,
at a body with no field projections.** The claim of
`CalleeEntryReady.ownersFieldsOwnedBigCallRefines_linked` from a body that `checkOwnedBigWith`
accepts (`accepted`), which `checkOwnedBigOn` then accepts at every profile
(`checkOwnedBigOn_of_false`). It holds for every program. -/
theorem CalleeEntryReady.ownersOwnedBigCallRefines_linked (ready : input.CalleeEntryReady)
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
    {owners : List Name}
    (avoid : callsAvoidOwners (members.map Input.declaration) owners = true)
    (distinct :
      ∀ d ∈ members.map Input.declaration, d.name ∈ owners →
        (d.params.toList.map (·.fvarId.name)).Nodup)
    {bigsOf : Name → List FVarId} {memberFuel : Nat}
    (ownersChecked :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration, d.name ∈ owners →
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleFunctions members links selection false intIds d.name =
              some callee.lowered.function ∧
            module.ownedBigMember (profile entry entryHeap) (members.map Input.declaration) owners
              bigsOf memberFuel callee = true)
    (accepted :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ((profile entry entryHeap).ownedBig && globalsAbsent input.program input.function &&
          checkOwnedBigWith input.directContext
            (module.closedContractCall (profile entry entryHeap) (members.map Input.declaration)
              (ready.callee body input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)))
            (fun owned => module.ownedCallWith (profile entry entryHeap)
              (members.map Input.declaration)
              (ownedCallArguments (members.map Input.declaration) owners bigsOf bigs owned)
              (ready.callee body input.program
                (ContractLayer.extend runtime (MpzGhost.withWord entry entryHeap).headed)))
            (profile entry entryHeap).boxHeader.isSome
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
  ready.ownersFieldsOwnedBigCallRefines_linked body links linked isScalar sliced callees notExtern
    lines bodies bigLets profile module avoid distinct ownersChecked
    fun entry entryHeap => by
      have checks := accepted entry entryHeap
      rw [Bool.and_eq_true] at checks ⊢
      exact ⟨checks.1, checkOwnedBigOn_of_false _ checks.2⟩

/-- **A member on the line route has a generated callee at every program and runtime that passes
a test it passes.** For an input whose `LineCalleeReady` holds, at every checked program `program`,
runtime `runtime` and function map `functions` with the function of the input at its name
(`lookup`), and at every test `check` of the generated callees that accepts
`LineCalleeReady.callee` (`checked`): some generated callee has the declaration of the input, the
context of the input and its function in `functions`, and passes `check`. It is the premise
`ownersChecked` of `CalleeEntryReady.ownersOwnedBigCallRefines_linked` at one member, with
`BodyModule.ownedBigMember` for `check`. -/
theorem LineCalleeReady.checkedCallee (ready : input.LineCalleeReady) (program : CheckedProgram)
    (runtime : Runtime.Interface) {functions : Name → Option Clight.Function}
    (lookup : functions input.declaration.name = some input.function)
    {check : GeneratedCallee program runtime → Bool}
    (checked : check (ready.callee program runtime) = true) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      functions input.declaration.name = some callee.lowered.function ∧ check callee = true :=
  ⟨ready.callee program runtime, rfl, rfl, lookup, checked⟩

end Input

end Closing

end CertiLean.EndToEnd
