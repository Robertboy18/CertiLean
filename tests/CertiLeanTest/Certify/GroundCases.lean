/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Ground

/-!
# The run of `pickPair` on each `Bool`

`pickPair` (`CertiLeanTest.Certify.Ground`) takes `b : Bool`, a `UInt8` scalar in the impure
LCNF of Lean 4.35's compiler, cases on it, and in each arm reads a constructor static and returns
it: the arm for `false` (tag `0`) returns `pickPair._closed_0` and the arm for `true` (tag `1`)
returns `pickPair._closed_1` (`pickPair_casesReturn`, by the kernel's evaluation of
`EndToEnd.casesReturn?` on the recorded body). From the claim `pickPair_refines` that
`certilean pickPair` proves, `pickPair_returns` derives the run of the Clight function of
`pickPair` from the initial memory of `pickPair.certified.program` with the Clight value of `b` (the
run of `EndToEnd.GroundConstructorInitialRuns`, by
`EndToEnd.GroundCallRefinesFrom.casesImmediates`):
the call returns the pointer to the block of the address of the static of the arm for `b`, and the
source state related to the initial memory holds at that address the uncounted constructor object
of `(3, 4)` or `(5, 6)`, tag `0` with the boxed payloads `[3, 4]` or `[5, 6]`
(`EndToEnd.constructorLiteralObject`), the constructor literal of the recorded declaration of the
static (`pickPair_literal`, by the kernel's evaluation of `EndToEnd.constructorLiteral?`), which the
final memory of the call represents at that block (`EndToEnd.RepresentsConstructor`). And
`pickPair_keeps` gives that every Clight run from the initial memory over the generated runtime
over a base whose external calls preserve the read-only blocks ends in a memory that represents
that object at that block (`EndToEnd.RunsKeepConstructor.generatedRuntime`).
-/

namespace CertiLean.Tactic.GroundTests

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Global (initialMemory)

/-- The closed term that the arm of `pickPair` for `b` reads and returns. -/
def pickPairStatic (b : Bool) : Name :=
  if b then `CertiLean.Tactic.GroundTests.pickPair._closed_1
  else `CertiLean.Tactic.GroundTests.pickPair._closed_0

/-- The body of `pickPair` cases on its parameter, at position `0`, and its arm for the tag of
`b` (`0` for `false`, `1` for `true`) reads `pickPairStatic b` and returns it. -/
theorem pickPair_casesReturn (b : Bool) :
    EndToEnd.casesReturn? pickPair.certified.declaration.params.toList (if b then 1 else 0)
      pickPair.certified.code = some (0, pickPairStatic b) := by
  cases b <;> kernel_rfl

/-- The parameter `b` of `pickPair`, of type `UInt8`, has the generated type of every `UInt8`
scalar. -/
theorem pickPair_typed (value : UInt8) :
    ParametersTyped pickPair.certified.declaration.params.toList [.scalar (.uint8 value)] := by
  have parameterTypes :
      pickPair.certified.declaration.params.toList.map (·.type) = [.const `UInt8 []] := by
    kernel_rfl
  obtain ⟨parameter, parameters, typeEq⟩ := List.map_eq_singleton_iff.mp parameterTypes
  rw [parameters]
  exact .cons (by rw [typeEq]; exact .scalar (.uint8 value)) .nil

/-- The recorded declaration of the closed term of the arm of `pickPair` for `b` returns the
constructor of tag `0` (`Prod.mk`) with the payloads `[3, 4]` for `true` and `[5, 6]` for `false`
(`EndToEnd.constructorLiteral?`). -/
theorem pickPair_literal (b : Bool) :
    ∀ static ∈ pickPair.certified.record.internalized.declarations.toList,
      static.name = pickPairStatic b →
      EndToEnd.constructorLiteral? static = some (0, if b then [3, 4] else [5, 6]) := by
  have evaluated :
      (pickPair.certified.record.internalized.declarations.toList.filter
          (·.name == pickPairStatic b)).map EndToEnd.constructorLiteral? =
        [some (0, if b then [3, 4] else [5, 6])] := by
    cases b <;> kernel_rfl
  intro static member name
  have literal : EndToEnd.constructorLiteral? static ∈ [some (0, if b then [3, 4] else [5, 6])] :=
    evaluated ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨member, by simp [name]⟩)
  exact List.mem_singleton.mp literal

/-- `pickPair b` from the initial memory of `pickPair.certified.program` (the run of
`EndToEnd.GroundConstructorInitialRuns` at `pickPair_refines`): for some source addresses of the
closed terms, world and objects at the addresses, the source state
`GroundStatics.initialSourceOf` of the objects is related to that memory, the object at the
address of `pickPairStatic b` is the uncounted constructor object of tag `0` with the boxed
payloads `[3, 4]` for `true` and `[5, 6]` for `false` (`EndToEnd.constructorLiteralObject`), and
the call of the Clight function of `pickPair` with the `UInt8` value of `b` returns the pointer to
the block of that address, in a final memory that represents that object at that block. -/
theorem pickPair_returns (b : Bool) (caller : Clight.Function)
    (callerLocals : ClightSemantics.LocalEnvironment
      (clightModel pickPair.certified.program (EndToEnd.dispatcher pickPair.certified.program)))
    (callerTemps : ClightSemantics.TempEnvironment
      (clightModel pickPair.certified.program (EndToEnd.dispatcher pickPair.certified.program)))
    (continuation : ClightSemantics.Continuation
      (clightModel pickPair.certified.program (EndToEnd.dispatcher pickPair.certified.program)))
    (temporary : Clight.Ident) :
    ∃ memory, initialMemory pickPair.certified.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → CertiLean.Runtime.HeapObject),
        AllocationStateRelation EndToEnd.dispatcherIds
          ((GroundStatics.mk pickPair.certified.statics address).PointerBlock
            pickPair.certified.program.input) allocation
          (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
        objects (address (pickPairStatic b)) =
          EndToEnd.constructorLiteralObject 0 (if b then [3, 4] else [5, 6]) ∧
        ∃ finalMemory traces,
          ClightSemantics.Steps
            (clightModel pickPair.certified.program (EndToEnd.dispatcher pickPair.certified.program))
            (Laws.Clight1FunctionEntry pickPair.certified.program
              (EndToEnd.dispatcher pickPair.certified.program))
            (.calling (.internal pickPair.certified.function)
              [EndToEnd.scalarValue (.uint8 (if b then 1 else 0))]
              (.call (some temporary) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set temporary
                (.pointer (allocation.embedding.toBlock (address (pickPairStatic b))) Offset.zero))
              finalMemory) ∧
          EndToEnd.RepresentsConstructor finalMemory
            (allocation.embedding.toBlock (address (pickPairStatic b)))
            (EndToEnd.constructorLiteralObject 0 (if b then [3, 4] else [5, 6])) := by
  obtain ⟨memory, initialized, address, allocation, objects, -, -, -, -, related, values, -, -,
    runs⟩ := pickPair_refines
  have member : ∃ identifier, (pickPairStatic b, identifier) ∈ pickPair.certified.statics := by
    cases b
    · exact ⟨_, List.mem_cons_self⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨_, member⟩ := member
  obtain ⟨static, staticMember, staticName, tag, payloads, literal, object_eq⟩ := values _ member
  rw [pickPair_literal b static staticMember staticName, Option.some.injEq, Prod.mk.injEq]
    at literal
  obtain ⟨rfl, rfl⟩ := literal
  obtain ⟨finalMemory, traces, steps, represents⟩ :=
    runs (pickPair_casesReturn b) member (arguments := [.scalar (.uint8 (if b then 1 else 0))])
      (by simp [Source.Claim.Immediate.Fits]) (pickPair_typed _) rfl (fun _ => by cases b <;> rfl)
      caller callerLocals callerTemps continuation temporary
  rw [object_eq] at represents
  exact ⟨memory, initialized, address, allocation, objects, related, object_eq, finalMemory,
    traces, steps, represents⟩

/-- Every Clight run of `pickPair.certified.program` from its initial memory, over the generated
runtime over a base `base` whose external calls preserve the read-only blocks (with the empty
interface, `EndToEnd.preservesReadOnlyBlocks_empty`, the runtime `EndToEnd.dispatcher`), ends in
a memory that represents at the block of the address of the static of the arm for `b` the
uncounted constructor object of `(3, 4)` or `(5, 6)` (`EndToEnd.RunsKeepConstructor` of
`pickPair_refines` with `EndToEnd.RunsKeepConstructor.generatedRuntime`). -/
theorem pickPair_keeps (b : Bool) {base : CompCert.V318.Concrete.Runtime.Interface}
    (preserves : base.PreservesReadOnlyBlocks) (ids : EmitC.ProjectionHeaderClight.Identifiers) :
    ∃ memory, initialMemory pickPair.certified.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation),
        ∀ (source target : ClightSemantics.State (clightModel pickPair.certified.program
            (GeneratedRuntime base pickPair.certified.program ids)))
          (traces : List (clightModel pickPair.certified.program
            (GeneratedRuntime base pickPair.certified.program ids)).Trace),
          source.memory = memory →
          ClightSemantics.Steps
            (clightModel pickPair.certified.program
              (GeneratedRuntime base pickPair.certified.program ids))
            (Laws.Clight1FunctionEntry pickPair.certified.program
              (GeneratedRuntime base pickPair.certified.program ids))
            source traces target →
          EndToEnd.RepresentsConstructor target.memory
            (allocation.embedding.toBlock (address (pickPairStatic b)))
            (EndToEnd.constructorLiteralObject 0 (if b then [3, 4] else [5, 6])) := by
  obtain ⟨memory, initialized, address, allocation, objects, -, -, -, -, -, values, keeps, -,
    -⟩ := pickPair_refines
  have member : ∃ identifier, (pickPairStatic b, identifier) ∈ pickPair.certified.statics := by
    cases b
    · exact ⟨_, List.mem_cons_self⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨_, member⟩ := member
  obtain ⟨static, staticMember, staticName, tag, payloads, literal, object_eq⟩ := values _ member
  rw [pickPair_literal b static staticMember staticName, Option.some.injEq, Prod.mk.injEq]
    at literal
  obtain ⟨rfl, rfl⟩ := literal
  refine ⟨memory, initialized, address, allocation, fun source target traces memory_eq steps => ?_⟩
  rw [← object_eq]
  exact (keeps _ member).generatedRuntime preserves _ ids memory_eq steps

end CertiLean.Tactic.GroundTests
