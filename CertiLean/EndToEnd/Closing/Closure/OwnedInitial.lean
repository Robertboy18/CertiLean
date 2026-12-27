/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.OwnedCallsAt
public import CertiLean.EndToEnd.Closing.Counted.Initial

/-!
# The closure heap relation of a body with owned releases, satisfiable at the initial memory

`ModuleEntryClosureOwnedRefinesAt` (`EndToEnd/Closing/Closure/OwnedCallsAt.lean`) is the run of a
body that releases owned parameters before its `cases` part from every caller whose memory has the
counts and relates the closure objects of the source heap to their blocks (`WithCounts 0 …` of
`EmbeddedClosureHeapRelation`), back to a memory with both. Both hold at the initial memory of the
program for the source state of no object only: no object needs a count and no object is a
closure. This module states the claim together with that satisfiability witness:

* `ClosureHeapInitial program projectionIds code`: the program has an initial memory with a world
  at its frontier and a valid reserved set at which some source state is related to the memory and
  has the counts and the closure blocks at `code`; `ClosureHeapInitial.of_world` gives it at every
  program with an initial world of no statics (`GroundValueInitialWorld … [] [] []`), whose source
  heap is empty (`GroundValueInitialWorld.heap_eq_none`);
* `ModuleEntryClosureOwnedInitialRefines program runtime projectionIds globals P function
  declaration body code keep tagged shared room closures applyClosure`: `ClosureHeapInitial` and
  `ModuleEntryClosureOwnedRefinesAt`, two separate facts: the witness that the caller conditions
  hold at one memory (the initial memory, at an empty source heap), and the run from every caller
  memory that meets them back to one. The witness gives neither condition at the memory of a
  caller, so both stay premises of every call;
* `ModuleEntryClosureOwnedRefinesAt.initial`: `ModuleEntryClosureOwnedRefinesAt` gives it at every
  program with an initial world of no statics. `Closing.Input.emptyInitialWorld_header` gives that
  world for the program of every input at the inline-closure header;
* `ModuleEntryClosureSpinesInitialRefines`: `ClosureHeapInitial` and
  `ModuleEntryClosureSpinesRefinesTo`, the same for the callers whose arguments are spine values;
* `Closing.Input.CalleeEntryReady.headerEntryClosureOwnedPapRefinesAt`: the claim
  `ModuleEntryClosureOwnedRefinesAt` of a body at the inline-closure header that releases owned
  parameters before its `cases` part, calls no function and partially applies the functions of a
  list `paps` (none included), certified at the pointed closure relation of its generated callee;
  the corollary at no closure application and no spine of
  `Closing.Input.CalleeEntryReady.headerEntryClosureSpinesPapRefinesTo`, the claim
  `ModuleEntryClosureSpinesRefinesTo` of such a body that may also apply closures in front of its
  `cases` part and read spine positions;
* `ModuleEntryClosureCountedInitialRefines` and `ModuleEntryClosureCountedRefinesAt.initial`: the
  same start for the claim `ModuleEntryClosureCountedRefinesAt` of a body that releases nothing;
* `Closing.Input.CalleeEntryReady.entryClosureRefinesAt`: that claim of a body that applies
  closures, with no other declaration, at the binders of
  `Closing.Input.CalleeEntryReady.entryClosurePapRefines` in their order.

For every program, runtime, projection identifiers, module, code map, predicates `keep`, `tagged`
and `shared`, room and closure applications. Compiler IR → C refinement.

What the witness does not give: `ClosureHeapInitial` only shows that the caller conditions of the
`…RefinesAt` claims (the counts `WithCounts 0` and `EmbeddedClosureHeapRelation`) are satisfiable,
at a source heap with no object. It places no closure-valued argument in the initial memory, and it
does not discharge these conditions for a caller: the second conjunct of each `…InitialRefines`
claim still assumes them at every call. A call whose arguments are closures needs a caller memory
that holds their blocks; this module constructs none. `ClosureHeapPlaced.of_world`
(`EndToEnd/Closing/Closure/HeapPlaced.lean`) gives such a memory for one closure with no fixed
argument: the memory after its emitted allocation from the initial memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
`ClosureHeapInitial program projectionIds code`: the program has an initial memory `memory` with a
world `allocation` at its frontier and a reserved set `reserved` of valid blocks such that some
source state is in `AllocationStateRelation` at `projectionIds` with the world and `memory`, with
the counts at headroom 0 and every closure object of its heap related to its block at the code map
`code` (`WithCounts 0 …` of `EmbeddedClosureHeapRelation`). A witness that the caller conditions
of the claims that keep the counts and the closure blocks are satisfiable; the related source state
may have no object, and no argument is placed.
-/
def ClosureHeapInitial (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (reserved : Block → Prop) (allocation : BlockAllocation),
      (∀ block, reserved block → memory.validBlock block) ∧
        allocation.targetNext = memory.nextBlock ∧
        ∃ state, AllocationStateRelation projectionIds reserved allocation state memory ∧
          WithCounts 0 (fun allocation sourceState memory =>
              EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
            allocation state memory

/-- **The caller conditions are satisfiable at the initial memory, at an empty source heap.** A
program with an initial world
of no statics (`GroundValueInitialWorld … [] [] []`) has `ClosureHeapInitial` at every projection
identifiers and code map: the world relates its source state
(`GroundValueInitialWorld.allocationStateRelation_ids`), its reserved blocks are valid and its
target frontier is that of the memory; its source heap is empty
(`GroundValueInitialWorld.heap_eq_none`), so it has the counts
(`GroundValueInitialWorld.countsReady`) and no closure object to relate. The witness holds
no object, so it says nothing about a caller whose arguments are closures. -/
theorem ClosureHeapInitial.of_world {program : CheckedProgram}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (projectionIds : ProjectionHeaderClight.Identifiers) (code : Name → Value) :
    ClosureHeapInitial program projectionIds code := by
  obtain ⟨memory, initialized, _, allocation, _, world⟩ := found
  exact ⟨memory, initialized, _, allocation, world.2.1, world.2.2.2.1, _,
    world.allocationStateRelation_ids projectionIds, world.countsReady 0,
    fun source _ _ _ _ lookup => nomatch (world.heap_eq_none source).symm.trans lookup⟩

/--
`ModuleEntryClosureOwnedInitialRefines program runtime projectionIds globals P function declaration
body code keep tagged shared room closures applyClosure`: the caller conditions of the claim
`ModuleEntryClosureOwnedRefinesAt` are satisfiable at the initial memory of `program`, at a source
state with no object (`ClosureHeapInitial`), and `function` refines `body` from every caller that
meets them back to a memory that meets them (`ModuleEntryClosureOwnedRefinesAt`). The witness is
built from an empty source heap (`ClosureHeapInitial.of_world`): it gives neither the counts nor
`EmbeddedClosureHeapRelation` at the memory of a caller, so both stay premises of every call.
-/
def ModuleEntryClosureOwnedInitialRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (room : Nat) (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ClosureHeapInitial program projectionIds code ∧
    ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function declaration
      body code keep tagged shared room closures applyClosure

/-- **The closure-owned claim with its satisfiability witness.** At a program with an initial world of no
statics, `ModuleEntryClosureOwnedRefinesAt` gives `ModuleEntryClosureOwnedInitialRefines`, by
`ClosureHeapInitial.of_world`. For every code map. -/
theorem ModuleEntryClosureOwnedRefinesAt.initial {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {body : Code .impure} {code : Name → Value}
    {keep tagged shared : Param .impure → Bool} {room : Nat} {closures : Bool}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : ModuleEntryClosureOwnedRefinesAt program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure) :
    ModuleEntryClosureOwnedInitialRefines program runtime projectionIds globals P function
      declaration body code keep tagged shared room closures applyClosure :=
  ⟨ClosureHeapInitial.of_world found projectionIds code, refines⟩

/--
`ModuleEntryClosureSpinesInitialRefines program runtime projectionIds globals P function declaration
body code keep tagged shared spines room closures applyClosure`: the caller conditions of the claim
`ModuleEntryClosureSpinesRefinesTo` are satisfiable at the initial memory of `program`, at a source
state with no object (`ClosureHeapInitial`), and `function` refines `body` from every caller that
meets them and whose arguments are spine values at `spines` back to a memory that meets them
(`ModuleEntryClosureSpinesRefinesTo`). The witness is built from an empty source heap
(`ClosureHeapInitial.of_world`): it gives neither the counts nor `EmbeddedClosureHeapRelation` at
the memory of a caller, so both stay premises of every call. Certify states it with
`ClosureHeapInitial.of_world` at the initial world of the input.
-/
def ModuleEntryClosureSpinesInitialRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ClosureHeapInitial program projectionIds code ∧
    ModuleEntryClosureSpinesRefinesTo program runtime projectionIds globals P function declaration
      body code keep tagged shared spines room closures applyClosure

namespace Closing

section OwnedPap

/- The binders of `Input.CalleeEntryReady.headerEntryClosureOwnedPapRefines`, in its order, and the
spines, `applies` and `untagged` of `headerEntryClosureSpinesPapRefinesTo`. -/
variable {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (inline : input.inlineClosure = true) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : GlobalInfo} (keep tagged shared : Param .impure → Bool) (room : Nat)
    (closures : Bool) (sharedClosures : closures = true → ∀ param, shared param = false)
    {paps : List Name} (spines : List (FVarId × List Nat)) (applies : Bool)
    (untagged : applies = true → ∀ param, tagged param = false)
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
    (callees :
      CalleesRun (input.headerProgram inline) (input.headerRuntime inline)
        Program.GeneratedMainInlineHeader.identifiers.projection code call)
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (memberCallees :
      ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline)),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))
              Program.GeneratedMainInlineHeader.identifiers.projection
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)
    (paramsNodup : (input.declaration.params.toList.map fun param => param.fvarId.name).Nodup)

include ready body inline links linked keep tagged shared room closures sharedClosures callees
  reads results memberCallees notExtern nodup paramsNodup

include untagged in
/--
**A body at the inline-closure header that releases owned parameters, applies closures in front of
its `cases` part or reads spine positions, calls no function and partially applies functions
refines back to the callers that hold the counts and the closure blocks (compiler IR → C refinement).**

`headerEntryClosureOwnedPapRefinesAt` for a body certified by `ClosureCasesReadyOn … paps applies
[] false spines` at the last index `PointedClosureRelation` of its generated callee (`bodyReady`),
which may apply closures in front of its `cases` part when `applies` holds, under the premise that
`tagged` then selects no parameter (`untagged`), and whose `cases` blocks may read the locals of
`spines`: `function` refines `body` from the callers whose arguments are moreover
`ParametersSpines spines` (`ModuleEntryClosureSpinesRefinesTo`), by
`Input.CalleeEntryReady.headerEntryClosureSpinesCallsRefinesTo` at no other declaration. For every
program, runtime, module, code map, list `paps`, spines and closure application. The members
also pass the setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.headerEntryClosureSpinesPapRefinesTo
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureCasesReadyOn input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        paps applies [] false spines (fun _ => none)
        ((input.declaration.params.toList.filter keep).map Param.fvarId) []
        ((input.declaration.params.toList.filter tagged).map Param.fvarId)
        ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code
        (PointedClosureRelation (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline))
          (ready.callee body (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).directContext))
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureSpinesRefinesTo (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      (members.map Input.declaration) input.function input.declaration input.code code keep
      tagged shared spines room closures (MatchedApplyClosure call) := by
  have claim := ready.headerEntryClosureSpinesCallsRefinesTo body inline links linked
    (others := []) keep tagged shared room closures sharedClosures (paps := paps) spines applies
    untagged callees reads results (by simpa only [List.append_nil] using memberCallees)
    (fun _ member => absurd member List.not_mem_nil)
    (by simpa only [List.append_nil] using notExtern)
    (by simpa only [List.append_nil] using nodup) paramsNodup pointers
    (fun _ _ => by simp only [List.append_nil]; exact bodyReady) guarded
  simpa only [List.append_nil] using claim

/--
**A body at the inline-closure header that releases owned parameters before its `cases` part,
calls no function and partially applies functions refines back to the callers that hold the counts
and the closure blocks (compiler IR → C refinement).**

`headerEntryClosureOwnedPapRefines` with the claim `ModuleEntryClosureOwnedRefinesAt`: for an input
with the entry facts `ready` and the body facts `body` at the inline-closure header, a body
`input.code` certified by `ClosureCasesReady … paps` at the last index `PointedClosureRelation` of
its generated callee (`bodyReady`), for every list `paps` of partially applied functions (the
empty one included), and a code map `code` that points every function of its context to the block
of its emitted C function (`pointers`, for every `f`, not only those of `paps`):
`Input.CalleeEntryReady.headerEntryClosureSpinesPapRefinesTo` at no closure application in front
of the `cases` part and no spine. The bodies of the line route
(`Input.LineCalleeReady.calleeBody`, at `paps = []`) and of the line route after partial
applications (`Input.PapLineCalleeReady.calleeBody`) give `body`. The members also pass the
setter check at `calls = false` (`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.headerEntryClosureOwnedPapRefinesAt
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body (input.headerProgram inline)
              (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
                (input.headerRuntime inline))).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureCasesReady input.programCertificate (input.headerProgram inline)
        (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
          (input.headerRuntime inline))
        Program.GeneratedMainInlineHeader.identifiers.projection (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee body (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline)))
        paps ((input.declaration.params.toList.filter keep).map Param.fvarId) []
        ((input.declaration.params.toList.filter tagged).map Param.fvarId)
        ((input.declaration.params.toList.filter shared).map Param.fvarId) input.code
        (PointedClosureRelation (input.headerProgram inline)
          (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
            (input.headerRuntime inline))
          (ready.callee body (input.headerProgram inline)
            (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
              (input.headerRuntime inline))).directContext))
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureOwnedRefinesAt (input.headerProgram inline)
      (ClosureApplicationRuntimeLayer.extend (input.headerProgram inline)
        (input.headerRuntime inline))
      Program.GeneratedMainInlineHeader.identifiers.projection globals
      (members.map Input.declaration) input.function input.declaration input.code code keep
      tagged shared room closures (MatchedApplyClosure call) :=
  (ready.headerEntryClosureSpinesPapRefinesTo body inline links linked keep tagged shared room
    closures sharedClosures [] false nofun callees reads results memberCallees notExtern nodup
    paramsNodup pointers bodyReady guarded).owned

end OwnedPap

end Closing

/--
`ModuleEntryClosureCountedInitialRefines program runtime projectionIds globals P function
declaration body code applyClosure`: the caller conditions of the claim
`ModuleEntryClosureCountedRefinesAt` are satisfiable at the initial memory of `program`, at a
source state with no object (`ClosureHeapInitial`), and `function` refines `body` from every caller
that meets them back to a memory that meets them (`ModuleEntryClosureCountedRefinesAt`). The
witness is built from an empty source heap (`ClosureHeapInitial.of_world`): it gives neither the
counts nor `EmbeddedClosureHeapRelation` at the memory of a caller, so both stay premises of every
call.
-/
def ModuleEntryClosureCountedInitialRefines (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ClosureHeapInitial program projectionIds code ∧
    ModuleEntryClosureCountedRefinesAt program runtime projectionIds globals P function
      declaration body code applyClosure

/-- **The counted closure claim with its satisfiability witness.** At a program with an initial world of no
statics, `ModuleEntryClosureCountedRefinesAt` gives `ModuleEntryClosureCountedInitialRefines`, by
`ClosureHeapInitial.of_world`. For every code map. -/
theorem ModuleEntryClosureCountedRefinesAt.initial {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
    {declaration : Decl .impure} {body : Code .impure} {code : Name → Value}
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (found : ∃ memory, Global.initialMemory program.input = some memory ∧
      ∃ address allocation objects,
        GroundValueInitialWorld program [] [] [] memory address allocation objects)
    (refines : ModuleEntryClosureCountedRefinesAt program runtime projectionIds globals P function
      declaration body code applyClosure) :
    ModuleEntryClosureCountedInitialRefines program runtime projectionIds globals P function
      declaration body code applyClosure :=
  ⟨ClosureHeapInitial.of_world found projectionIds code, refines⟩

namespace Closing

section Pap

/- The binders of `Input.CalleeEntryReady.entryClosurePapRefines`, in its order. -/
variable {input : Input}
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) {program : CheckedProgram}
    [same : Input.SameInput program input.program] {base : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {members : List Input}
    {globals : GlobalInfo}
    {paps : List Name}
    {call :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {code : Name → Value}
    (callees : CalleesRun program base projectionIds code call)
    (reads :
      ∀ name arguments state finalState result,
        call name arguments state finalState result →
          ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (results :
      ∀ {name : Name} {arguments : List CertiLean.Runtime.Value}
        {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
        call name arguments state finalState result → result.IsObject)
    (memberCallees :
      ∀ member ∈ members,
        ∃ callee :
            GeneratedCallee program (ClosureApplicationRuntimeLayer.extend program base),
          callee.declaration = member.declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            moduleLinkedFunctions members links member.declaration.name =
              some callee.lowered.function ∧
            CalleeBodyReadyAt input.programCertificate program
              (ClosureApplicationRuntimeLayer.extend program base) projectionIds
              (members.map Input.declaration)
              ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
                globals)
              (moduleLinkedFunctions members links) callee true [] callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map fun member => member.declaration.name).Nodup)

include linked callees reads results memberCallees notExtern nodup

/--
**A body that applies closures refines back to the closure blocks, at the entry facts of the
callee route (compiler IR → C refinement).** `Input.CalleeEntryReady.entryClosurePapRefines` with the claim
`ModuleEntryClosureCountedRefinesAt`, at the same binders in the same order, so that certify states
both from the same arguments: `Input.CalleeEntryReady.entryClosureCalleesRefinesAt` with no other
declaration (`others = []`), so the body's closure map is `fun _ => none`. Its premise `pointers`
is asked of every function, not only of those of `paps`. For every list `paps` of partially
applied functions, `[]` included. The members also pass the setter check at `calls = false`
(`guarded`, `Runtime.declsGuarded false`).
-/
theorem Input.CalleeEntryReady.entryClosureRefinesAt
    (pointers :
      ∀ {f : Name} {info : Direct.FunctionInfo}
        (source :
          CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
            (ready.callee body program
              (ClosureApplicationRuntimeLayer.extend program base)).directContext
            LP64ClightContext.context f info)
        block,
        (clightModel program (ClosureApplicationRuntimeLayer.extend program base)).findSymbol
            source.identifier = some block →
          code f = .pointer block Offset.zero)
    (bodyReady :
      ClosureBodyReady input.programCertificate program
        (ClosureApplicationRuntimeLayer.extend program base) projectionIds
        (members.map Input.declaration)
        ((Source.Model.prims.withApplyClosure (MatchedApplyClosure call)).withPartialApply
          globals)
        (moduleLinkedFunctions members links)
        (ready.callee body program (ClosureApplicationRuntimeLayer.extend program base))
        paps (fun _ => none) input.code)
    (guarded : CertiLean.Runtime.declsGuarded false (members.map Input.declaration) = true) :
    ModuleEntryClosureCountedRefinesAt program
      (ClosureApplicationRuntimeLayer.extend program base) projectionIds globals
      (members.map Input.declaration) input.function input.declaration input.code code
      (MatchedApplyClosure call) := by
  have appended : members.map Input.declaration = (members ++ []).map Input.declaration := by
    rw [List.append_nil]
  rw [appended] at memberCallees bodyReady ⊢
  exact ready.entryClosureCalleesRefinesAt body links linked callees reads results memberCallees
    (fun _ other => by cases other) (fun _ other => by cases other)
    (by simpa only [List.append_nil] using notExtern)
    (by simpa only [List.append_nil] using nodup) pointers bodyReady guarded

end Pap

end Closing

end CertiLean.EndToEnd
