/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closure.Compare
public import CertiLean.Contract.Counted.Shaped
public import CertiLean.Contract.Header
public import CertiLean.Contract.Module
public import CertiLean.EndToEnd.Closing.Closure.Owned
public import CertiLean.Simulation.Concrete.Heap.Counted.ExternalUnion

/-!
# The module claim of a closure body with contract calls at the inline-closure header

A body on the line route whose `cases` arms call a comparison of the contract registry
(`let y := Nat.decEq a b`, certified by `ClosureCasesReadyOn.contractLet`) runs at a runtime with
the contracts of the slow paths, whose ghost reads the entry world and the entry heap. Its claim
is that of `ModuleEntryClosureSpinesRefinesAt` from the callers whose world is tied to that ghost:

* `Closing.Input.headerClosureContractRuntime input inline entry entryHeap`: the rules of
  `lean_apply_n` (`ClosureApplicationRuntimeLayer.extend`) over the data runtime layers with the
  contracts at the ghost `MpzGhost.withWord entry entryHeap` (`EndToEnd.headerContractRuntime`),
  over the program `input.headerProgram inline`;
* `Closing.Input.headerClosureContractProfile`: the profile of the contract route at that program
  and runtime (`BodyProfile.headerContractAt`), at which `BodyModule.contractCall` checks the
  contract calls of the bodies (`ClosureCasesReadyOn.contractLet_of_check`);
* `ModuleEntryClosureContractsRefines … runtime …`: for every entry world `entry` and entry heap
  `entryHeap`, `ModuleEntryClosureSpinesRefinesAt` at `runtime entry entryHeap` and the one further
  caller premise `MpzTied (MpzGhost.withWord entry entryHeap) entry`, which every caller world
  meets at its own allocation and heap (`MpzGhost.withWord_mpzTied`);
* `Closing.Input.LineCalleeReady.headerEntryClosureContractsRefines`: an input on the line route at
  the inline-closure header whose body is certified by `ClosureCasesReadyOn` over the contract
  functions `input.contractFunctionsTied links selection false intIds` has that claim (claim
  compiler IR → C refinement), from `Closing.moduleEntryClosureSpinesRefinesAt_closed` with the laws of the tie
  (`MpzGhost.Framed`, `MpzGhost.keepsErase`, `MpzTied.of_heap_eq`) and the contract primitives
  of `Input.CalleeEntryReady.closurePrimitivesRefineAt` at the module (`CallsRefineAt.of_unnamed`)
  and at the closure layer (`CallsRefineAt.externalUnion`);
* `Closing.Input.LineCalleeReady.headerEntryClosureContractsRefinesOver`: the same claim at the
  runtime `lean_apply_n` over the contract layer over every family of runtimes `base` and for
  every contract map `contracts` whose calls refine there (`refines`), of which
  `headerEntryClosureContractsRefines` is the case of the contract runtime and the contract
  functions above.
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

/--
`ModuleEntryClosureContractsRefines program runtime …`: for every entry world `entry` and entry
heap `entryHeap`, `function` refines `body` at `runtime entry entryHeap` from every caller of
`ModuleEntryClosureSpinesRefines` whose world is moreover tied to the ghost
`MpzGhost.withWord entry entryHeap` (`ModuleEntryClosureSpinesRefinesAt … [MpzTied …]`), with the
closure heap relation and that tie after the return. Compiler IR → C refinement.
-/
def ModuleEntryClosureContractsRefines (program : CheckedProgram)
    (runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (globals : GlobalInfo)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (body : Code .impure) (code : Name → Value) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    ModuleEntryClosureSpinesRefinesAt program (runtime entry entryHeap) projectionIds globals P
      function declaration body code keep tagged shared spines room closures applyClosure
      [MpzTied (MpzGhost.withWord entry entryHeap) entry]

namespace Closing

/-- The rules of `lean_apply_n` over the data runtime layers over `dispatcherBase` at the
generated-main projection identifiers with the contracts of the slow paths at the ghost
`MpzGhost.withWord entry entryHeap`, over the program `input.headerProgram inline`. -/
noncomputable abbrev Input.headerClosureContractRuntime (input : Input)
    (inline : input.inlineClosure = true) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
    (headerContractRuntime (input.headerProgram inline) entry entryHeap)

/-- The profile of the contract route at the inline-closure header (`BodyProfile.headerContractAt`)
at the program `input.headerProgram inline` and the runtime
`input.headerClosureContractRuntime inline entry entryHeap`, with the data runtime layers lifted
to the contract layer and to the closure layer (`DataRuntimeIncludes.lift`): the profile of the
checks of the contract calls of `ClosureCasesReadyOn.contractLet_of_check` in the bodies of
`headerEntryClosureContractsRefines`. -/
noncomputable def Input.headerClosureContractProfile (input : Input)
    (inline : input.inlineClosure = true) (globals : GlobalInfo) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile (input.headerProgram inline)
      (input.headerClosureContractRuntime inline entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContractAt input inline globals rfl
    (((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _)

/--
**A body of the line route at the inline-closure header whose arms call the functions of a
contract map refines from callers tied to the ghost of the entry world, at every runtime under the
contract layer (compiler IR → C refinement).**

`moduleEntryClosureSpinesRefinesAt_closed` for an input on the line route (`Input.LineCalleeReady`)
evaluated with the inline-closure header (`inline`), at the program `input.headerProgram inline`,
for every entry world `entry` and entry heap `entryHeap` at the runtime `lean_apply_n`
(`ClosureApplicationRuntimeLayer.extend`) over `ContractLayer.extend (base entry entryHeap) ghost`
at the ghost `ghost := MpzGhost.withWord entry entryHeap`, for every family of runtimes `base` and
every map `contracts` of names to C functions whose calls refine there under the closure heap
relation and the tie (`refines`), with the further caller premise `MpzTied ghost entry`. The body
is certified by `ClosureCasesReadyOn … spines contracts …`; the module's calls by
`moduleClosedCallsRefine_linked`, the calls of `contracts` at the module of `members` none of whose
names is a modeled extern (`CallsRefineAt.of_unnamed`) and under the closure layer
(`CallsRefineAt.externalUnion`); the laws of the tie are those of the frame law of
`MpzGhost.withWord` (`MpzGhost.withWord_framed`); the members also pass the setter check at
`calls = false` (`guarded`, `Runtime.declsGuarded false`). It holds for every program, every runtime
family and every contract map with `refines`.
-/
theorem Input.LineCalleeReady.headerEntryClosureContractsRefinesOver {input : Input}
    (ready : input.LineCalleeReady) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : GlobalInfo} (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool) (sharedClosures : closures = true → ∀ param, shared param = false)
    (applies : Bool) (untagged : applies = true → ∀ param, tagged param = false)
    {base : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {contracts : Name → Option Clight.Function}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
    (refines :
      ∀ entry entryHeap,
        CallsRefineAt (WithCounts 0 fun allocation state memory =>
            EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
              ∀ premise ∈ [MpzTied (MpzGhost.withWord entry entryHeap) entry],
                premise allocation state memory)
          (input.headerProgram inline)
          (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap))
          Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration] contracts
          Source.Model.prims.call)
    (callees :
      ∀ entry entryHeap,
        CalleesRun (input.headerProgram inline)
          (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap))
          Program.GeneratedMainInlineHeader.identifiers.projection code call)
    (calleesWith :
      ∀ entry entryHeap,
        CalleesRunWith (input.headerProgram inline)
          (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap))
          Program.GeneratedMainInlineHeader.identifiers.projection code call
          [MpzTied (MpzGhost.withWord entry entryHeap) entry])
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (memberCallees :
      ∀ entry entryHeap, ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap))),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap)))
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (paramsNodup : (input.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (bodyReady :
      ∀ entry entryHeap,
        ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap)))
          Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
          ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
            globals)
          (moduleLinkedFunctions members links)
          (ready.callee (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap))))
          [] applies [] false spines contracts
          ((input.declaration.params.toList.filter keep).map Param.fvarId) []
          ((input.declaration.params.toList.filter tagged).map Param.fvarId)
          ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureContractsRefines (input.headerProgram inline)
      (fun entry entryHeap =>
        ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (ContractLayer.extend (base entry entryHeap) (MpzGhost.withWord entry entryHeap)))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      (members.map Input.declaration) input.function input.declaration input.code code keep
      tagged shared spines room closures (MatchedApplyClosure call) := by
  intro entry entryHeap
  have framed := MpzGhost.withWord_framed entry entryHeap
  exact moduleEntryClosureSpinesRefinesAt_closed rfl
    (moduleClosedCallsRefine_linked rfl links linked (memberCallees entry entryHeap) notExtern
      nodup fun _ => guarded).1
    (moduleClosedCallsRefine_linked rfl links linked (memberCallees entry entryHeap) notExtern
      nodup fun _ => guarded).2
    (countedApplicationsRefine (callees entry entryHeap) reads)
    (MatchedApplyClosure.isObject results)
    (countedApplicationsRefineWith (calleesWith entry entryHeap) reads
      (List.forall_mem_cons.mpr ⟨framed.keepsIncrementZero entry, fun _ member => nomatch member⟩)
      (List.forall_mem_cons.mpr ⟨framed.keepsDecrement entry, fun _ member => nomatch member⟩)
      (List.forall_mem_cons.mpr ⟨framed.keepsRelease entry, fun _ member => nomatch member⟩))
    (List.forall_mem_cons.mpr ⟨framed.keepsPreserveTarget entry, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsDecrement entry, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsRelease entry, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨MpzGhost.keepsErase _ entry, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsFree entry, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsIncrementZero entry, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr ⟨framed.keepsLetAssign entry, fun _ member => nomatch member⟩)
    (List.forall_mem_cons.mpr
      ⟨fun _ _ _ _ tied heap_eq => tied.of_heap_eq heap_eq, fun _ member => nomatch member⟩)
    keep tagged shared paramsNodup sharedClosures untagged
    ⟨_, rfl, rfl, rfl, bodyReady entry entryHeap, fun member => by cases member⟩ ready.value
    (CallsRefineAt.externalUnion ((refines entry entryHeap).of_unnamed (Q := members.map Input.declaration)
      (fun _ _ _ _ _ called => by
        have primName := Source.Model.Prim.mem_primNames called
        refine ⟨fun d member named => ?_, fun d member named => ?_⟩
        · rw [List.mem_singleton] at member
          subst member
          exact ready.notExtern (by rw [named]; exact primName)
        · obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp member
          exact notExtern other otherMem (by rw [named]; exact primName))
      fun _ _ _ _ _ _ _ mapped => mapped) _)


/--
**A body of the line route at the inline-closure header whose arms call comparisons of the
contract registry refines from callers tied to the ghost of the entry world (compiler IR → C refinement).**

`moduleEntryClosureSpinesRefinesAt_closed` for an input on the line route (`Input.LineCalleeReady`)
evaluated with the inline-closure header (`inline`), at the program `input.headerProgram inline`,
for every entry world `entry` and entry heap `entryHeap` at the runtime
`input.headerClosureContractRuntime inline entry entryHeap` with the generated-main projection
identifiers, and the further caller premise `MpzTied (MpzGhost.withWord entry entryHeap) entry`,
whose laws are those of the frame law of `MpzGhost.withWord` (`MpzGhost.withWord_framed`). The
premises are those of `Input.LineCalleeReady.headerEntryClosureSpinesRefines` at that runtime for
every entry world and entry heap, with the calls of `call` also counted runs at the tie
(`calleesWith`) and the body certified by `ClosureCasesReadyOn … spines contracts …` at the contract
functions `contracts := input.contractFunctionsTied links selection false intIds` of a contract
selection that slices the program (`sliced`), whose typed calls refine under the closure heap
relation and the tie by `Input.CalleeEntryReady.closurePrimitivesRefineAt` at the `lean_is_scalar`
layer of the data runtime, at the module of `members` none of whose names is a modeled extern
(`CallsRefineAt.of_unnamed`) and under the closure layer (`CallsRefineAt.externalUnion`):
`headerEntryClosureContractsRefinesOver` at the data runtime layers and those primitives.
The members also pass the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.LineCalleeReady.headerEntryClosureContractsRefines {input : Input}
    (ready : input.LineCalleeReady) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : GlobalInfo} (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool) (sharedClosures : closures = true → ∀ param, shared param = false)
    (applies : Bool) (untagged : applies = true → ∀ param, tagged param = false)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
    (callees :
      ∀ entry entryHeap,
        CalleesRun (input.headerProgram inline)
          (headerContractRuntime (input.headerProgram inline) entry entryHeap)
          Program.GeneratedMainInlineHeader.identifiers.projection code call)
    (calleesWith :
      ∀ entry entryHeap,
        CalleesRunWith (input.headerProgram inline)
          (headerContractRuntime (input.headerProgram inline) entry entryHeap)
          Program.GeneratedMainInlineHeader.identifiers.projection code call
          [MpzTied (MpzGhost.withWord entry entryHeap) entry])
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (memberCallees :
      ∀ entry entryHeap, ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee (input.headerProgram inline)
              (input.headerClosureContractRuntime inline entry entryHeap),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate (input.headerProgram inline)
              (input.headerClosureContractRuntime inline entry entryHeap)
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (paramsNodup : (input.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (bodyReady :
      ∀ entry entryHeap,
        ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
          (input.headerClosureContractRuntime inline entry entryHeap)
          Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
          ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
            globals)
          (moduleLinkedFunctions members links)
          (ready.callee (input.headerProgram inline)
            (input.headerClosureContractRuntime inline entry entryHeap))
          [] applies [] false spines (input.contractFunctionsTied links selection false intIds)
          ((input.declaration.params.toList.filter keep).map Param.fvarId) []
          ((input.declaration.params.toList.filter tagged).map Param.fvarId)
          ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureContractsRefines (input.headerProgram inline)
      (input.headerClosureContractRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      (members.map Input.declaration) input.function input.declaration input.code code keep
      tagged shared spines room closures (MatchedApplyClosure call) :=
  ready.headerEntryClosureContractsRefinesOver inline links linked keep tagged shared spines room
    closures sharedClosures applies untagged
    (base := fun _ _ => DataRuntime dispatcherBase (input.headerProgram inline)
      Program.GeneratedMainInlineHeader.identifiers.projection)
    (fun entry entryHeap => by
      have primitives :=
        ready.toCalleeEntryReady.closurePrimitivesRefineAt links linked
          (DataRuntimeIncludes.dataRuntime dispatcherBase (input.headerProgram inline)
            Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
          (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection) sliced
          (intIds := intIds) (MpzGhost.withWord_framed entry entryHeap) (entry := entry)
          (code := code)
          (extra := []) (fun _ member => nomatch member)
      rw [program_eq_headerProgram input inline] at primitives
      exact primitives)
    callees calleesWith reads results memberCallees notExtern nodup paramsNodup bodyReady guarded

end Closing

end CertiLean.EndToEnd
