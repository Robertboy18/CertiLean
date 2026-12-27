/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closure.Compare
public import CertiLean.Contract.ShapedHeaders
public import CertiLean.EndToEnd.Closing.Covered.Module
public import CertiLean.EndToEnd.Rows.NatArithLeaf
public import CertiLean.Simulation.Concrete.Heap.Covered.LeafImage

/-!
# The covered claim of a module of inputs with big-number leaves

* `KeepsDecrement.and`, `KeepsRelease.and`, `KeepsErase.and`, `KeepsFree.and`: two premises that
  survive a step of one of these kinds survive it together (as `TieKeeps.and` and the others).
* `CoveredLeafModule.returning_of_mpzTied`: `CoveredLeafModule.returning_of_imageArguments` at the
  premise `MpzTied ghost.headed (BlockAllocation.entry .one digits) ∧ tie`, for a ghost whose headed ghost
  is framed, every table of digits `digits` and a premise `tie` with the keeping laws that holds at the image, from every caller
  world.
* `CoveredLeafModule.coveredEntryRefines`: every signature of a `CoveredLeafModule` at the
  premise `MpzTied ghost.headed (BlockAllocation.entry .one digits) ∧ True`, for a ghost whose headed
  ghost is framed, has the claim of the covered route `CoveredEntryRefines`
  (`CoveredLeafModule.returning_of_mpzTied`).

For an input evaluated with the inline-closure header and a module of inputs `members`, whose
Clight functions `Closing.moduleFunctions members` maps by declaration name:

* `Closing.Input.exists_coveredLeafModule`: at every runtime that includes the rules of the five
  data runtime layers at `input.headerProgram inline` (`DataRuntimeIncludes`; the runtime
  `input.headerRuntime inline` of the header profile is one, and so is every union on top of it),
  when every member has a generated callee over `input.headerProgram inline` and the runtime with
  its declaration, the base context of the input and the member's function, whose body passes
  `checkLeafBodyAt projections` (at `true` also with projection `let`s in front) with the extern
  check `leafExtern` of an extern function map whose every entry is a Nat operation (`ops`), and no
  member is named by a modeled extern, the declarations of the members form a `CoveredLeafModule` at
  the extern function map and `MpzTied ghost entry ∧ tie` (`CoveredLeafModule.exists_of_header`).
* `Closing.Input.leafEntryRefines`: at the same premises, at the ghost `ghost.headed` of the route
  at `BlockAllocation.entry .one digits` and the premise `True`, every member has a signature with its
  declaration, function and cost at which `CoveredEntryRefines` holds.
* `Closing.Input.headerLeafRuntime`, `Closing.Input.leafEntryRefines_selected`: the runtime of
  `input.headerRuntime inline` with the contracts of the Nat arithmetic and of the contract layer
  at the headed ghost of `MpzGhost.withMalloc (BlockAllocation.entry .one digits) entryHeap`, for every
  table of digits `digits` and every entry heap, at which
  `leafEntryRefines` holds for the extern function map `selectedFunctions selected` of every
  selection of Nat kinds without `.mod` whose slices are in the program, with no premise `data` or
  `ops`.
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
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- Two predicates that survive a nonfinal source decrement and its target effect
(`KeepsDecrement`) survive it together. -/
theorem KeepsDecrement.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsDecrement first) (keepsSecond : KeepsDecrement second) :
    KeepsDecrement fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation step effect both =>
    ⟨keepsFirst relation step effect both.1, keepsSecond relation step effect both.2⟩

/-- Two predicates that survive the source erasure of a heap object and the free of its block
(`KeepsRelease`) survive it together. -/
theorem KeepsRelease.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsRelease first) (keepsSecond : KeepsRelease second) :
    KeepsRelease fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation lookup freed both =>
    ⟨keepsFirst relation lookup freed both.1, keepsSecond relation lookup freed both.2⟩

/-- Two predicates that survive the source erasure of a heap object with no target write
(`KeepsErase`) survive it together. -/
theorem KeepsErase.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsErase first) (keepsSecond : KeepsErase second) :
    KeepsErase fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation lookup both =>
    ⟨keepsFirst relation lookup both.1, keepsSecond relation lookup both.2⟩

/-- Two predicates that survive the free of a range of a block that holds no object of the source
heap (`KeepsFree`) survive it together. -/
theorem KeepsFree.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsFree first) (keepsSecond : KeepsFree second) :
    KeepsFree fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation avoids freed both =>
    ⟨keepsFirst relation avoids freed both.1, keepsSecond relation avoids freed both.2⟩

/--
**A module with extern `let`s and big-number leaves whose premise is the tie of a headed ghost
returns at the top level (compiler IR → C refinement under `tie`, all programs).** For a ghost `ghost` whose
headed ghost is framed (`framed`) and a module `P` that is a `CoveredLeafModule` at the premise
`MpzTied ghost.headed (BlockAllocation.entry .one digits) ∧ tie`, where `tie` keeps the laws of the leaf
route (`keeps`, `keepsIncrement`, `keepsDecrement`, `keepsRelease`, `keepsErase`, `keepsFree`,
`keepsStore`, `keepsPreserve`): for a name that `signatures` maps to `signature` and arguments
placed by a heap image as in `CoveredLeafModule.returning_of_imageArguments`, when `tie` holds at
the source state of the image in every world with its `HeapBoundary` (`holds`), every closed call
of `P` of the name on the source arguments is matched, at every call continuation, by the call of
the generated C function: it returns a value related to the source result in a world extending
the first. The tie of the headed ghost holds at the image (`HeapImage.source_mpzTied`) and keeps
the laws (the keeps lemmas of `MpzGhost.Framed`, joined to those of `tie` by the `.and`
lemmas), and the caller premise is `True`.
-/
theorem CoveredLeafModule.returning_of_mpzTied
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} {digits : DigitTable} (framed : ghost.headed.Framed)
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (module : CoveredLeafModule projectionIds primitives P functions
      (fun allocation state memory =>
        MpzTied ghost.headed (BlockAllocation.entry .one digits) allocation state memory ∧
          tie allocation state memory) signatures)
    (keeps : TieKeeps projectionIds tie)
    (keepsIncrement : KeepsIncrementZero tie)
    (keepsDecrement : KeepsDecrement tie)
    (keepsRelease : KeepsRelease tie)
    (keepsErase : KeepsErase tie)
    (keepsFree : KeepsFree tie)
    (keepsStore : KeepsReplaceStore tie)
    (keepsPreserve : KeepsPreserveTarget tie)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (typed : ParametersTyped signature.callee.declaration.params.toList inputs.sources)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (signature.callee.lowered.function.parameters.map Prod.snd)
        (inputs.targets initialMemory))
    (holds :
      ∀ allocation,
        HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
            (headroom + signature.cost) allocation inputs.image.source
            (inputs.image.target initialMemory).1 →
          tie allocation inputs.image.source (inputs.image.target initialMemory).1) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + signature.cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name inputs.sources inputs.image.source
              finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal signature.callee.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  have both := (framed.keeps projectionIds (BlockAllocation.entry .one digits)).and keeps
  module.returning_of_imageArguments (above := fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun tied => tied.1.2) both
    (KeepsIncrementZero.and (framed.keepsIncrementZero _) keepsIncrement)
    (KeepsDecrement.and (framed.keepsDecrement _) keepsDecrement)
    (KeepsRelease.and (framed.keepsRelease _) keepsRelease)
    (KeepsErase.and (MpzGhost.keepsErase _ _) keepsErase)
    (KeepsFree.and (framed.keepsFree _) keepsFree)
    (KeepsReplaceStore.and (framed.keepsReplaceStore _) keepsStore)
    (KeepsPreserveTarget.and (framed.keepsPreserveTarget _) keepsPreserve) signature_eq
    inputs initialMemory room typed unshared casted fun allocation boundary =>
      ⟨trivial, HeapImage.source_mpzTied _ _ _ _, holds allocation boundary⟩

/-- Every signature of a module with extern `let`s and big-number leaves at the tie of a headed
ghost has the claim of the covered route (`CoveredLeafModule.returning_of_mpzTied` at the premise
`True`). -/
theorem CoveredLeafModule.coveredEntryRefines
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {ghost : MpzGhost} {digits : DigitTable} (framed : ghost.headed.Framed)
    (module : CoveredLeafModule projectionIds primitives P functions
      (fun allocation state memory =>
        MpzTied ghost.headed (BlockAllocation.entry .one digits) allocation state memory ∧ True)
      signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) :
    CoveredEntryRefines projectionIds primitives P name signature := by
  intro inputs initialMemory _ room typed unshared casted
  refine module.returning_of_mpzTied framed (.trivial _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ signature_eq inputs
    initialMemory room typed unshared casted ?_ <;> (repeat intro) <;> trivial

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Tactic.Header.NatArithRun

namespace Closing

namespace Input

/--
**A module of inputs whose generated bodies pass the check with Nat extern `let`s in front is a
module with big-number leaves, for all programs.** For an input evaluated with the inline-closure
header (`inline`), a runtime `runtime` that includes the rules of the five data runtime layers at
`input.headerProgram inline` and the generated-main projection identifiers (`data`;
`input.headerRuntime inline` is one, `DataRuntimeIncludes.dataRuntime`, and so is every union on top
of it, `DataRuntimeIncludes.lift`), a profile `callProfile` at the arities of the members'
declarations, a call table `module` over `moduleFunctions members`, an extern call table
`externModule` over the extern function map `externFunctions` and costs `costs`, a ghost `ghost` of
the route at `entry` and a premise `tie` kept by target-only activity (`keeps`) and by the
allocation of a big number (`grows`): let every entry of the extern function map be a Nat operation
that no member is named by (`ops`), let every member have a generated callee with its declaration,
the base context of the input and the member's function, whose body passes
`checkLeafBodyAt projections` (at `true` also with projection `let`s in front) on its owned
parameters with the call check of the call table and the extern check `leafExtern` within a budget
at most the member's cost (`callees`); let no member be named by a modeled extern (`notExtern`), the
declaration names be distinct (`nodup`) and every member's parameters distinct (`distinct`). Then
signatures exist that make the members' declarations a `CoveredLeafModule` at the extern function
map and `MpzTied ghost entry ∧ tie`, and map every member's name to a callee of its declaration with
the member's function at its cost (`CoveredLeafModule.exists_of_header`, `moduleFunctions_of_mem`).
-/
theorem exists_coveredLeafModule (input : Input) (inline : input.inlineClosure = true)
    (projections : Bool) {members : List Input} {externFunctions : Name → Option Clight.Function}
    {runtime : Concrete.Runtime.Interface}
    (data : DataRuntimeIncludes runtime (input.headerProgram inline)
      Program.GeneratedMainInlineHeader.identifiers.projection)
    (callProfile : BodyProfile (input.headerProgram inline) runtime
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (externModule : BodyModule (input.headerProgram inline) externFunctions)
    (costs : Name → Nat)
    {ghost : MpzGhost} {entry : BlockAllocation} [ghost.Route entry]
    {tie : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsPreserveTarget tie)
    (grows : ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
      ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
      ⦃memory later : Memory.State⦄,
      tie allocation state memory → AllocationStateRelation ids reserved allocation state memory →
        memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
          tie laterAllocation (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1
            later)
    (ops : ∀ name function, externFunctions name = some function →
      ∃ op : Contract.NatArith, op.Stepped ∧ Source.canonical name = op.source ∧
        ReturnsApply (input.headerProgram inline) runtime ghost op function ∧
        ∀ member ∈ members, Source.canonical member.declaration.name ≠ op.source)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline) runtime,
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget steps, budget ≤ costs member.declaration.name ∧
          checkLeafBodyAt projections callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            (leafExtern callProfile externModule (members.map Input.declaration)
              callee.directContext callee.lowered.function)
            fuel budget steps (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    ∃ signatures : Name → Option (CountedSignature input.programCertificate
        (input.headerProgram inline) runtime),
      CoveredLeafModule Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          (members.map Input.declaration) externFunctions
          (fun allocation state memory =>
            MpzTied ghost entry allocation state memory ∧ tie allocation state memory)
          signatures ∧
        ∀ member ∈ members, ∃ signature, signatures member.declaration.name = some signature ∧
          signature.callee.declaration = member.declaration ∧
          signature.cost = costs member.declaration.name ∧
          signature.callee.lowered.function = member.function := by
  obtain ⟨signatures, covered, named, -⟩ := CoveredLeafModule.exists_of_header projections
    (ghost := ghost) (entry := entry)
    input.programCertificate [] (input.inlineHeader_build_eq inline)
    (GlobalInfo.ofDecls (members.map Input.declaration)) data callProfile module externModule costs
    keeps grows
    (fun name function lookup => (ops name function lookup).imp fun _ op =>
      ⟨op.1, op.2.1, op.2.2.1, fun d mem => by
        obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
        exact op.2.2.2 member inMembers⟩)
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact callees member inMembers)
    (by rw [List.map_map]; exact nodup)
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun _ _ _ _ _ call d mem same => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact notExtern member inMembers (same ▸ Source.Model.Prim.mem_primNames call))
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct member inMembers)
  refine ⟨signatures, covered, fun member mem => ?_⟩
  obtain ⟨signature, signature_eq, declaration_eq, cost_eq, lookup⟩ :=
    named _ (List.mem_map_of_mem mem)
  exact ⟨signature, signature_eq, declaration_eq, cost_eq,
    Option.some.inj (lookup.symm.trans (moduleFunctions_of_mem nodup mem))⟩

/--
**Every member of a module of inputs whose generated bodies pass the check with Nat extern `let`s
in front has the claim of the covered route, for all programs and every runtime with the data
rules.** At the premises of `exists_coveredLeafModule` at the headed ghost `ghost.headed` of the
route at `BlockAllocation.entry .one` and the premise `True`, every member has a counted signature
with its
declaration, its Clight function and its cost at which `CoveredEntryRefines` holds for its name
in the module of the members' declarations (`CoveredLeafModule.coveredEntryRefines`).
-/
theorem leafEntryRefines (input : Input) (inline : input.inlineClosure = true)
    (projections : Bool) {members : List Input} {externFunctions : Name → Option Clight.Function}
    {runtime : Concrete.Runtime.Interface}
    (data : DataRuntimeIncludes runtime (input.headerProgram inline)
      Program.GeneratedMainInlineHeader.identifiers.projection)
    (callProfile : BodyProfile (input.headerProgram inline) runtime
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (externModule : BodyModule (input.headerProgram inline) externFunctions)
    (costs : Name → Nat)
    {ghost : MpzGhost} {digits : DigitTable}
    [route : ghost.headed.Route (BlockAllocation.entry .one digits)]
    (ops : ∀ name function, externFunctions name = some function →
      ∃ op : Contract.NatArith, op.Stepped ∧ Source.canonical name = op.source ∧
        ReturnsApply (input.headerProgram inline) runtime ghost.headed op function ∧
        ∀ member ∈ members, Source.canonical member.declaration.name ≠ op.source)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline) runtime,
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget steps, budget ≤ costs member.declaration.name ∧
          checkLeafBodyAt projections callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            (leafExtern callProfile externModule (members.map Input.declaration)
              callee.directContext callee.lowered.function)
            fuel budget steps (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    ∀ member ∈ members, ∃ signature : CountedSignature input.programCertificate
        (input.headerProgram inline) runtime,
      signature.callee.declaration = member.declaration ∧
        signature.callee.lowered.function = member.function ∧
        signature.cost = costs member.declaration.name ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          (members.map Input.declaration) member.declaration.name signature := by
  obtain ⟨_, covered, named⟩ :=
    input.exists_coveredLeafModule inline projections data callProfile module externModule costs
      (ghost := ghost.headed) (entry := BlockAllocation.entry .one digits)
      (tie := fun _ _ _ => True) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) ops callees notExtern nodup distinct
  intro member mem
  obtain ⟨signature, signature_eq, declaration_eq, cost_eq, function_eq⟩ := named member mem
  exact ⟨signature, declaration_eq, function_eq, cost_eq,
    covered.coveredEntryRefines route.framed signature_eq⟩

/-- The runtime of the leaf route at the inline-closure header: the data runtime layers of
`input.headerRuntime inline` with the contracts of `Contract.NatArith.family`, then those of the
contract layer, at the headed ghost of
`MpzGhost.withMalloc (BlockAllocation.entry .one digits) entryHeap` for the table of digits `digits`
(the order of `EndToEnd.headerNatArithRuntime`). -/
noncomputable abbrev headerLeafRuntime (input : Input) (inline : input.inlineClosure = true)
    (digits : DigitTable) (entryHeap : CertiLean.Runtime.Heap) : Concrete.Runtime.Interface :=
  ContractLayer.extend
    (extend (input.headerRuntime inline)
      (MpzGhost.withMalloc (BlockAllocation.entry .one digits) entryHeap).headed)
    (MpzGhost.withMalloc (BlockAllocation.entry .one digits) entryHeap).headed

/--
**Every member of a module of inputs whose generated bodies pass the check with `let`s of a
selection of Nat operations in front has the claim of the covered route, for all programs.** For
an input evaluated with the inline-closure header, a list `selected` of Nat kinds without `.mod`
(`noMod`) whose slices are in `input.program` (`natSliced`, `Slice.ofInput`), the extern function
map `selectedFunctions selected` and a module `members` that declares none of their operations
(`undeclared`), at the runtime `input.headerLeafRuntime inline digits entryHeap` and the premises
`callees`, `notExtern`, `nodup`, `distinct` of `leafEntryRefines`, every member has a counted
signature with its declaration, its Clight function and its cost at which `CoveredEntryRefines`
holds. The data rules and the contracts of the runtime are `contractLayer_extend_includes`, the
ghost is of the route (`MpzGhost.mallocHeaded_route`) and the premise `ops` is
`selectedFunctions_ops`. The profile `callProfile` is any profile at that runtime
(`BodyProfile.headerContractAt` at the data rules of `contractLayer_extend_includes` is one).
-/
theorem leafEntryRefines_selected (input : Input) (inline : input.inlineClosure = true)
    (projections : Bool) {members : List Input} {selected : List NatArithClight.Kind}
    (noMod : NatArithClight.Kind.mod ∉ selected)
    (natSliced : ∀ kind ∈ selected, Slice input.program kind)
    (digits : DigitTable) (entryHeap : CertiLean.Runtime.Heap)
    (callProfile : BodyProfile (input.headerProgram inline)
      (input.headerLeafRuntime inline digits entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (externModule : BodyModule (input.headerProgram inline) (selectedFunctions selected))
    (costs : Name → Nat)
    (undeclared : ∀ member ∈ members, ∀ kind ∈ selected,
      Source.canonical member.declaration.name ≠ (kindOp kind).source)
    (callees : ∀ member ∈ members,
      ∃ callee : GeneratedCallee (input.headerProgram inline)
          (input.headerLeafRuntime inline digits entryHeap),
        callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget steps, budget ≤ costs member.declaration.name ∧
          checkLeafBodyAt projections callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            (leafExtern callProfile externModule (members.map Input.declaration)
              callee.directContext callee.lowered.function)
            fuel budget steps (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    ∀ member ∈ members, ∃ signature : CountedSignature input.programCertificate
        (input.headerProgram inline) (input.headerLeafRuntime inline digits entryHeap),
      signature.callee.declaration = member.declaration ∧
        signature.callee.lowered.function = member.function ∧
        signature.cost = costs member.declaration.name ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration)))
          (members.map Input.declaration) member.declaration.name signature :=
  have includes := contractLayer_extend_includes
    (DataRuntimeIncludes.dataRuntime EndToEnd.dispatcherBase (input.headerProgram inline)
      Program.GeneratedMainInlineHeader.identifiers.projection)
    (MpzGhost.withMalloc (BlockAllocation.entry .one digits) entryHeap).headed
  have route := MpzGhost.mallocHeaded_route (BlockAllocation.entry .one digits) entryHeap
  input.leafEntryRefines (digits := digits) inline projections includes.1 callProfile module
    externModule costs
    (fun name function lookup =>
      (selectedFunctions_ops noMod
        (fun kind mem => input.program_eq_headerProgram inline ▸ natSliced kind mem)
        includes.1.isScalar includes.2.1 includes.2.2 route.framed
        (P := members.map Input.declaration)
        (fun _ mem => by
          obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
          exact undeclared member inMembers)
        name function lookup).imp
      fun _ ⟨stepped, canonical, returns, apart⟩ =>
        ⟨stepped, canonical, returns, fun member mem => apart _ (List.mem_map_of_mem mem)⟩)
    callees notExtern nodup distinct

end Input

end Closing

end CertiLean.EndToEnd
