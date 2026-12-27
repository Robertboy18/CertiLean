/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Body.CoveredReadProfile
public import CertiLean.EndToEnd.Closing.Covered.Module
public import CertiLean.EndToEnd.Closing.Warm.Tables

/-!
# The read routes from warm caller worlds

The analogue of `Closing.Input.coveredEntryRefines` (`Closing/Covered/Module.lean`) for members
whose bodies begin with reads of the tables of the call table (`checkReads`):

* `Closing.Input.exists_readModule persistent`: the members of a module of inputs whose generated
  bodies pass `checkReads persistent` form a `ReadModule persistent` at the premise
  `Closing.TablesWarm` of the tables of the call table, over the primitives that read the stored
  values of the tables (`Closing.tablesStored`), for every map `value` of values of the IR types of
  the once cells, with a counted signature per member at its declaration, Clight function and
  cost (`ReadModule.exists_of_header`). For all programs, modules and tables.
* `Closing.returns_of_coveredEntryRefinesWarm`: the claim of the covered route after reads
  (`CoveredEntryRefinesWarm` at `TablesWarm`) gives the C call from every caller memory whose
  tables are warm with tagged or scalar values, for arguments placed by a heap image after it.
* `Closing.returns_of_coveredEntryRefinesWarmFrom`: the claim after a caller state
  (`CoveredEntryRefinesWarmFrom` at `TablesWarm`) gives the C call from every caller state with
  uncounted objects whose tables are warm, the values of the entries heap addresses included
  (static strings), for arguments placed by a heap image after it.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing

namespace Input

/--
**The members of a module of inputs whose generated bodies pass a read check form a read module,
for all programs.** For an input evaluated with the inline-closure header (`inline`), a call table
`module` over `moduleFunctions members`, values `value` of the IR types of its once cells
(`valueTyped`), a profile `callProfile` at the primitives that read the stored values of the tables
of `module` with the arities of the members' declarations and costs `costs`: let every member have
a generated callee with its declaration, the base context of the input and the member's function,
whose body passes `checkReads persistent` (`checkPersistentReads` or `checkCoveredReads`) on its
owned parameters with the call check of the call table within a budget at most the member's cost
(`callees`); let every member have the resolved context of the input (`sameContext`), no member be
named by a modeled extern (`notExtern`) or by an entry of the tables (`apart`, a Boolean check), the
declaration names be distinct (`nodup`) and every member's parameters distinct (`distinct`). Then
some signatures make the members' declarations a `ReadModule persistent` at `TablesWarm members`
with the tables of `module`, and every member has a signature with its declaration, its Clight
function and its cost (`ReadModule.exists_of_header`). With
`CoveredReadModule.coveredEntryRefinesWarm` (at `false`) or `ReadModule.callRefines` every member
has the claim of its route.
-/
theorem exists_readModule (persistent : Bool) (input : Input) (inline : input.inlineClosure = true)
    {members : List Input}
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (value : Name → SourceValue)
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      ((Source.Model.prims.withWarmCells
          (tablesStored module.statics module.cells value)).withPartialApply
        (GlobalInfo.ofDecls (members.map Input.declaration))))
    (costs : Name → Nat)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
        (input.headerRuntime inline),
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs member.declaration.name ∧
          checkReads persistent module callee
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            fuel budget (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (sameContext : ∀ member ∈ members,
      member.resolved.context member.runtime = input.resolved.context input.runtime)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodup : (members.map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (valueTyped : ∀ entry ∈ module.cells, GeneratedValueType (value entry.1) entry.2.1)
    (apart : tablesApart (members.map (·.declaration.name)) module.statics module.cells = true) :
    ∃ signatures : Name → Option (CountedSignature input.programCertificate
        (input.headerProgram inline) (input.headerRuntime inline)),
      ReadModule persistent
          (TablesWarm members (input.headerProgram inline).input module.statics module.cells value)
          Program.GeneratedMainInlineHeader.identifiers.projection
          ((Source.Model.prims.withWarmCells
              (tablesStored module.statics module.cells value)).withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
          (members.map Input.declaration) signatures module.statics module.cells value ∧
        ∀ member ∈ members, ∃ signature, signatures member.declaration.name = some signature ∧
          signature.callee.declaration = member.declaration ∧
          signature.callee.lowered.function = member.function ∧
          signature.cost = costs member.declaration.name := by
  have undeclared := of_tablesApart (P := members.map Input.declaration)
    (by rw [List.map_map]; exact apart)
  obtain ⟨signatures, read, named⟩ := ReadModule.exists_of_header persistent
    input.programCertificate [] (input.inlineHeader_build_eq inline)
    (GlobalInfo.ofDecls (members.map Input.declaration))
    (tablesStored module.statics module.cells value)
    (above := TablesWarm members (input.headerProgram inline).input module.statics module.cells
      value)
    callProfile module costs
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      obtain ⟨callee, declaration_eq, base, lookup, checked⟩ := callees member inMembers
      refine ⟨callee, declaration_eq, base, lookup, checked, fun _ _ _ holds => ⟨?_, holds.2⟩⟩
      have context_eq : callee.directContext = member.directContext := by
        rw [callee.context_eq, base, declaration_eq, Input.directContext,
          sameContext member inMembers]
        rfl
      rw [context_eq]
      exact holds.1 member inMembers)
    (by rw [List.map_map]; exact nodup)
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun name _ _ _ _ call d mem same => by
      by_cases found : (tablesStored module.statics module.cells value name).isSome = true
      · rcases exists_mem_of_tablesStored found with ⟨entry, entryMem, rfl⟩ |
          ⟨entry, entryMem, rfl⟩
        · exact (undeclared d mem).1 entry entryMem same
        · exact (undeclared d mem).2 entry entryMem same
      · obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
        have other : tablesStored module.statics module.cells value name = none :=
          Option.not_isSome_iff_eq_none.mp found
        have primCall :
            (Source.Model.prims.withWarmCells
              (tablesStored module.statics module.cells value)).call name _ _ _ _ := call
        rw [CertiLean.Runtime.Primitives.withWarmCells_call_other other] at primCall
        exact notExtern member inMembers (same ▸ Source.Model.Prim.mem_primNames primCall))
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct member inMembers)
    (tablesWarm_transport members _ module.statics module.cells value)
    (tablesWarm_mono members _ module.statics module.cells value) valueTyped
    (fun _ entryMem {_ _ _ _} call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (tablesStored_of_static entryMem) call)
    (fun _ entryMem {_ _ _ _} call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (tablesStored_of_cell entryMem) call)
    (fun d mem =>
      ⟨fun entry entryMem => ((undeclared d mem).1 entry entryMem).symm,
        fun entry entryMem => ((undeclared d mem).2 entry entryMem).symm⟩)
  refine ⟨signatures, read, fun member mem => ?_⟩
  obtain ⟨signature, signature_eq, declaration_eq, cost_eq, lookup⟩ :=
    named _ (List.mem_map_of_mem mem)
  exact ⟨signature, signature_eq, declaration_eq,
    Option.some.inj (lookup.symm.trans (moduleFunctions_of_mem nodup mem)), cost_eq⟩

end Input

section

open CertiLean.CompCert.V318.Concrete.Laws

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}

/--
**The claim of the covered route after reads from every caller memory whose tables are warm with
tagged or scalar values, for all programs.** Let `CoveredEntryRefinesWarm` hold at `TablesWarm
members` of the tables `pointers` and `cells` with the values `value`, no entry of either table have
a heap address as its value, and the tables be warm in the caller's memory `initialMemory` at a set
`reserved` of its valid blocks (the globals of the entries) in some world. Then for arguments placed
by a heap image after `initialMemory`, every closed call of `P` of the name on them is matched, at
every call continuation, by the call of the generated function, returning a value related to the
result in some world. The image world avoids the caller's blocks
(`HeapBoundary.of_imageArgumentsFresh`), the memory of the image keeps them
(`HeapImage.preservesExistingBlocks_target`), and the tables stay warm there
(`tablesWarm_rebase`).
-/
theorem returns_of_coveredEntryRefinesWarm {members : List Input} {input : Clight.ProgramInput}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)} {name : Name}
    {signature : CountedSignature certified program runtime}
    (claim : CoveredEntryRefinesWarm (TablesWarm members input pointers cells value) projectionIds
      primitives P name signature)
    (unboxedStatics : ∀ entry ∈ pointers, ∀ address, value entry.1 ≠ .heap address)
    (unboxedCells : ∀ entry ∈ cells, ∀ address, value entry.1 ≠ .heap address)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (typed : ParametersTyped signature.callee.declaration.params.toList inputs.sources)
    (unshared : CertiLean.Source.Ownership.Invariant.ImageUnshared inputs.image
      (CertiLean.Runtime.ownedArguments
        (signature.callee.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted : ArgumentsCasted program runtime (inputs.image.target initialMemory).1
      (signature.callee.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory))
    {reserved : Block → Prop} (valid : ∀ block, reserved block → initialMemory.validBlock block)
    {callerAllocation : BlockAllocation}
    (warm : TablesWarm members input pointers cells value reserved callerAllocation initialMemory)
    {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
      Source.Model.enter Source.Model.leave name inputs.sources inputs.image.source finalState
      result)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    (isCall : continuation.IsCall) :
    ∃ resultValue finalMemory, ∃ finalAllocation : BlockAllocation, ∃ traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal signature.callee.lowered.function) (inputs.targets initialMemory)
            continuation (inputs.image.target initialMemory).1)
          traces (.returning resultValue continuation.callContinuation finalMemory) ∧
        finalAllocation.ValueRelation result resultValue := by
  obtain ⟨_, -, fresh, calls⟩ := claim inputs initialMemory room typed unshared casted
  have preserves := HeapImage.preservesExistingBlocks_target inputs.image initialMemory
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, related⟩ :=
    calls reserved (fun block member => preserves.validBlock (valid block member))
      (fun address below member => fresh address below (valid _ member))
      (tablesWarm_rebase members input pointers cells value unboxedStatics unboxedCells warm
        (preserves.preservesReservedBlocks valid))
      call isCall
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, related⟩

/--
**The claim of the covered route after reads from every caller state whose tables are warm, for
all programs.** Let `CoveredEntryRefinesWarmFrom` hold at `TablesWarm members` of the tables
`pointers` and `cells` with the values `value`. Let a caller state `base` carry the
`HeapBoundary` in the caller's memory `baseMemory` at the world `baseAllocation`, with the C values
`objects` of its objects, every object present below `next`, uncounted (such as the static strings
of the tables) with children well-formed below `next`, and owning no edge at or beyond `next`, and
let the tables be warm in `baseMemory` at a set `reserved` of its valid blocks (the globals of the
entries) that `baseAllocation` avoids. Then for arguments `values` placed by a heap image `image`
after `baseMemory`, every closed call of `P` of the name on them from
`HeapImage.sourceFrom base image` is matched, at every call continuation, by the call of the
generated function, returning a value related to the result in some world. The values of the
entries may be heap addresses: the image world extends `baseAllocation` and avoids `reserved`
(`CoveredEntryRefinesWarmFrom`), the memory of the image keeps the caller's blocks
(`HeapImage.preservesExistingBlocks_targetFrom`), and the tables stay warm there
(`tablesWarm_transport`).
-/
theorem returns_of_coveredEntryRefinesWarmFrom {members : List Input}
    {input : Clight.ProgramInput} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)} {name : Name}
    {signature : CountedSignature certified program runtime}
    (claim : CoveredEntryRefinesWarmFrom (TablesWarm members input pointers cells value)
      projectionIds primitives P name signature)
    {base : CertiLean.Runtime.State} {baseAllocation : BlockAllocation}
    {baseMemory : Memory.State} {objects : List Value} {image : HeapImage}
    {values : List ImageValue} {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (boundary :
      CertiLean.Simulation.Concrete.Heap.HeapBoundary projectionIds
        (LocalBlock HeapImage.noLocals) (fun _ => none) (headroom + signature.cost)
        baseAllocation base baseMemory)
    (next_eq : base.next = objects.length)
    (baseValues : ∀ value : ImageValue, value.WellFormed objects.length →
      baseAllocation.ValueRelation value.source (value.target objects))
    (present : ∀ address, address < base.next → (base.heap address).isSome)
    (baseObjects : ∀ address object, base.heap address = some object →
      object.header.references = .uncounted ∧
        ∃ fields : List ImageValue,
          object.payload.synchronousChildren? = some (fields.map ImageValue.source) ∧
            ∀ value ∈ fields, value.WellFormed base.next)
    (edges : ∀ target, base.next ≤ target → base.heapOwnedCount target = 0)
    (wellFormed : HeapImage.WellFormedFrom objects.length image)
    (formed : ∀ value ∈ values, value.WellFormed (objects.length + image.length))
    (unshared : ∀ index, objects.length ≤ index → index < objects.length + image.length →
      CertiLean.Runtime.ownedAddressCount index
        ((image.flatMap (·.objectFields) ++
            CertiLean.Runtime.ownedArguments
              (signature.callee.declaration.params.toList.map (·.borrow)) values).map
          ImageValue.source) ≤ 1)
    (typed :
      ParametersTyped signature.callee.declaration.params.toList (values.map ImageValue.source))
    (casted : ArgumentsCasted program runtime (HeapImage.targetFrom baseMemory objects image).1
      (signature.callee.lowered.function.parameters.map Prod.snd)
      (values.map (ImageValue.target (HeapImage.targetFrom baseMemory objects image).2)))
    {reserved : Block → Prop} (valid : ∀ block, reserved block → baseMemory.validBlock block)
    (avoids : baseAllocation.embedding.Avoids reserved)
    (warm : TablesWarm members input pointers cells value reserved baseAllocation baseMemory)
    {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
      Source.Model.enter Source.Model.leave name (values.map ImageValue.source)
      (HeapImage.sourceFrom base image) finalState result)
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    (isCall : continuation.IsCall) :
    ∃ resultValue finalMemory, ∃ finalAllocation : BlockAllocation, ∃ traces,
      ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal signature.callee.lowered.function)
            (values.map (ImageValue.target (HeapImage.targetFrom baseMemory objects image).2))
            continuation (HeapImage.targetFrom baseMemory objects image).1)
          traces (.returning resultValue continuation.callContinuation finalMemory) ∧
        finalAllocation.ValueRelation result resultValue := by
  obtain ⟨allocation, -, extension, avoidsLater, calls⟩ :=
    claim base baseAllocation baseMemory objects image values room boundary next_eq baseValues
      present baseObjects edges wellFormed formed unshared typed casted
  have preserves := HeapImage.preservesExistingBlocks_targetFrom image baseMemory objects
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, related⟩ :=
    calls reserved (fun block member => preserves.validBlock (valid block member))
      (avoidsLater reserved valid avoids)
      (tablesWarm_transport members input pointers cells value reserved baseAllocation allocation
        baseMemory _ warm extension (preserves.preservesReservedBlocks valid))
      call isCall
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, related⟩

end

end Closing

end CertiLean.EndToEnd
