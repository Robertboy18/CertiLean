/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Init.World
import CertiLean.Tactic.Axioms
import CertiLeanTest.Certify.ConstantRead
import CertiLeanTest.Certify.OnceInitCalls

/-!
# Initializer runs from the initial memory

An instance of every premise of `InitializerRun.ofInitialMemory` at a certified program: the
program of `bigWordAgain` has uniquely named definitions and an initial memory
(`Closing.Input.initialMemory_exists`), and at the empty list of statics the initializer calls,
the program facts, the distinct blocks and the defined slots hold trivially, with the fresh
temporaries of the LP64 lowering context. At the program of `bigWordAgain` and its static, the call
claim of `bigWordAgain` holds after the initializer run, from the initial memory. At the program of
`coldChar`, a static whose initializer is that of the closed term of `coldChar` has its initializer
call from every source state back to it, from the theorem of the call route on that initializer.
At the program of `bigWordAgain`, the call of the initializer of `bigWord` resolves to the function
that the program defines for it.
-/

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EndToEnd

namespace CertiLeanTest.Certify.InitWorld

open CertiLean.Tactic.ConstantReadTests

/-- The initializers of no statics run from the initial memory of the program of `bigWordAgain`,
with the blocks of the global symbols reserved, to a world related to the initial source state
with every symbol block valid. -/
theorem bigWordAgain_ofInitialMemory (value : Lean.Name → SourceValue) :
    ∃ memory, Global.initialMemory bigWordAgain.certified.input.program.input = some memory ∧
      ∃ final finalMemory,
        InitializerRun bigWordAgain.certified.input.program
          (dispatcher bigWordAgain.certified.input.program) [bigWordAgain.certified.input.directContext]
          value (Global.SymbolBlock bigWordAgain.certified.input.program.input) []
          (BlockAllocation.entry memory.nextBlock) memory final finalMemory ∧
        AllocationStateRelation dispatcherIds
          (Global.SymbolBlock bigWordAgain.certified.input.program.input) final
          (GroundStatics.initialSource 0 fun _ => "") finalMemory ∧
        ∀ block, Global.SymbolBlock bigWordAgain.certified.input.program.input block →
          finalMemory.validBlock block := by
  obtain ⟨memory, initialized⟩ := bigWordAgain.certified.input.initialMemory_exists
  exact ⟨memory, initialized,
    InitializerRun.ofInitialMemory (statics := []) (clightContext := LP64ClightContext.context)
      (locals := ClightSemantics.emptyLocalEnvironment _)
      bigWordAgain.certified.input.programCertificate.definitionNamesNodup initialized
      (.nil _) (fun _ member => nomatch member) .nil (fun _ => ⟨_, rfl⟩)
      (fun _ member => nomatch member)⟩

/-- The call claim of `bigWordAgain` from the initial memory of its program: for a static `static`
of the global of `bigWord` whose initializer call runs from the initial source state, with the
program facts of `DirectStatic.Ready` and a writable slot of the chunk of its value, the claim of
`bigWordAgain` (`StaticCallRefinesAt` over its table) holds after that initializer ran
(`StaticInitializedRefines`), with no placement premise. The initializer run, the program facts
and the slot are the inputs here. -/
theorem bigWordAgain_initializedRefines (value : Lean.Name → SourceValue) (static : DirectStatic)
    (name : static.name = ``CertiLean.Tactic.ConstantReadTests.bigWord)
    (identifier : static.identifier = EmitC.LP64ClightContext.sourceIdentifier
      "lp_certiLean_CertiLean_Tactic_ConstantReadTests_bigWord")
    {locals : ClightSemantics.LocalEnvironment
      (clightModel bigWordAgain.certified.input.program (dispatcher bigWordAgain.certified.input.program))}
    {finalState : CertiLean.Runtime.State}
    (calls :
      InitializerCallsRun bigWordAgain.certified.input.program
        (dispatcher bigWordAgain.certified.input.program) dispatcherIds value [static]
        (GroundStatics.initialSource 0 fun _ => "") finalState)
    (ready :
      static.Ready bigWordAgain.certified.input.program
        (dispatcher bigWordAgain.certified.input.program) [bigWordAgain.certified.input.directContext]
        value (Global.SymbolBlock bigWordAgain.certified.input.program.input)
        LP64ClightContext.context locals)
    (defined : ∃ slot : Clight.GlobVar Clight.CType,
      (static.identifier, .variable slot) ∈ bigWordAgain.certified.input.program.input.definitions ∧
        Global.initDataListSize slot.initializers =
          Int.ofNat (Memory.chunkSize (OnceStatics.slotChunk (value static.name))) ∧
        slot.readonly = false ∧ slot.volatile = false) :
    StaticInitializedRefines bigWordAgain.certified.input.program
      [bigWordAgain.certified.input.directContext]
      (StaticValues.mk ([static].map fun static => (static.name, static.identifier)).reverse value)
      bigWordAgain.certified.function bigWordAgain.certified.declaration bigWordAgain.certified.code := by
  have refines : StaticCallRefinesAt bigWordAgain.certified.input.program
      bigWordAgain.certified.input.directContext
      (StaticValues.mk ([static].map fun static => (static.name, static.identifier)).reverse value)
      bigWordAgain.certified.function bigWordAgain.certified.declaration bigWordAgain.certified.code := by
    show StaticCallRefinesAt _ _ (StaticValues.mk [(static.name, static.identifier)] value) _ _ _
    rw [name, identifier]
    exact bigWordAgain.certified.refines value
  exact StaticCallRefinesAt.initializedRefines refines (List.mem_singleton_self _)
    bigWordAgain.certified.input.programCertificate.definitionNamesNodup
    bigWordAgain.certified.input.initialMemory_exists calls
    (fun _ member => (List.mem_singleton.mp member) ▸ ready) (by simp)
    (fun _ => ⟨_, rfl⟩) (fun _ member => (List.mem_singleton.mp member) ▸ defined)

/-- The initializer call of a static of the program of `coldChar` whose initializer is that of the
closed term `coldChar._closed_0` and whose value is the scalar `97` (the character `'a'`), from every
source state back to it (`InitializerCallsRun.of_initRefines`): the premise `OnceInitRefines` of
that initializer is the theorem of the call route on it (`OnceInitRefines.of_computes_scalar`). -/
theorem coldChar_initializerCalls (value : Lean.Name → SourceValue) (static : DirectStatic)
    (initFunction : static.initFunction =
      OnceInitCalls.coldChar.certified.init._closed_0.certified.function)
    (stored : value static.name = .scalar (.uint32 97)) (state : CertiLean.Runtime.State) :
    InitializerCallsRun OnceInitCalls.coldChar.certified.program
      (dispatcher OnceInitCalls.coldChar.certified.program) dispatcherIds value [static] state
      state :=
  .of_initRefines (fun _ member => by
    obtain rfl := List.mem_singleton.mp member
    rw [initFunction, stored]
    exact .of_computes_scalar rfl
      (OnceInitCalls.coldChar.certified.init._closed_0.certified.computes _ ())) state

/-- The call target of the initializer of `bigWord` in the program of `bigWordAgain`, the field
`target` of `DirectStatic.Ready` (`DirectStatic.target_of_mem`): for a static whose initializer
identifier is that of `_init_` of `bigWord`, whose initializer function is the one that the program
defines there and whose Clight type is the return type of that function, the call of that
identifier resolves to that function in every temporary environment and memory, with no locals.
The kernel checks that the function has no parameters and the default calling convention. -/
theorem bigWordAgain_initializerTarget (static : DirectStatic)
    (initIdentifier : static.initIdentifier = EmitC.LP64ClightContext.sourceIdentifier
      "_init_lp_certiLean_CertiLean_Tactic_ConstantReadTests_bigWord")
    (found : bigWordAgain.certified.input.program.input.definitions.lookup static.initIdentifier =
      some (.function (.internal static.initFunction)))
    (valueType : static.valueType = static.initFunction.returnType)
    (temps : ClightSemantics.TempEnvironment
      (clightModel bigWordAgain.certified.input.program (dispatcher bigWordAgain.certified.input.program)))
    (memory : Memory.State) :
    ∃ target : GeneratedMainSimulation.ResolvedGlobalCallTarget
        (clightModel bigWordAgain.certified.input.program (dispatcher bigWordAgain.certified.input.program))
        (ClightSemantics.emptyLocalEnvironment _) temps memory static.initIdentifier []
        static.valueType Clight.defaultCallingConvention,
      target.calledFunction = .internal static.initFunction := by
  have shape : (match bigWordAgain.certified.input.program.input.definitions.lookup
      (EmitC.LP64ClightContext.sourceIdentifier
        "_init_lp_certiLean_CertiLean_Tactic_ConstantReadTests_bigWord") with
    | some (.function (.internal function)) =>
        decide (function.parameters = [] ∧
          function.callingConvention = Clight.defaultCallingConvention)
    | _ => false) = true := by
    decide +kernel
  rw [← initIdentifier, found] at shape
  have ⟨parameters, convention⟩ : static.initFunction.parameters = [] ∧
      static.initFunction.callingConvention = Clight.defaultCallingConvention :=
    of_decide_eq_true shape
  refine DirectStatic.target_of_mem
    bigWordAgain.certified.input.programCertificate.definitionNamesNodup (mem_of_lookup found) rfl ?_
    temps memory
  simp only [ClightSemantics.fundefType, ClightSemantics.functionType, parameters, convention,
    valueType, List.map_nil]

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms bigWordAgain_ofInitialMemory bigWordAgain_initializedRefines
  coldChar_initializerCalls bigWordAgain_initializerTarget

end CertiLeanTest.Certify.InitWorld
