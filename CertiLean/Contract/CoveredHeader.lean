/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Closing
public import CertiLean.Contract.Header
public import CertiLean.Simulation.Concrete.Body.Covered.Call
public import CertiLean.Simulation.Contract.CoveredContract

/-!
# Contract calls before a covered run at the contract header

* `BodyModule.contractCall`: the Boolean check of a contract call `let`: a call of a `Nat` or
  `Int` comparison (`CallResultType.contractNames`) or of a narrow `toNat` conversion
  (`Source.Model.narrowToNatNames`), or of a constant with the C function of one of them
  (`Source.canonical`, such as `Nat.ble` with that of `Nat.decLe`), on locals that
  `BodyModule.checkCall` accepts at the first call target with its name.
* `comparisonCall_pure_of_canonical`: a call of such a constant keeps the state and returns no
  heap reference, as the call of its canonical name does (`Source.Model.Prim.toCanonical`).
* `BodyModule.contractCall_sound`: a `let` that passes it is a `ContractLet`, for an ordinary
  call of the module and for a standard extern, at any primitives whose calls are the source
  model's.
* `EndToEnd.CoveredContractCallRefines`: the claim of a body that begins with contract calls and
  goes on with a covered run, at the contract runtime of every entry world and entry heap at the
  inline-closure header.
* `Closing.Input.CalleeEntryReady.coveredContractCallRefines`: it holds for every declaration
  whose body passes `checkCoveredContract` with the contract call check
  `BodyModule.contractCall` and the covered check `checkCoveredBody` with no call, for all
  programs.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- The check of a contract call `let` in the generated function `callee` of the module `P`: a
full application `f xs` to the locals `xs` of a comparison of `CallResultType.contractNames` or a
conversion of `Source.Model.narrowToNatNames`, or of a name whose canonical name
(`Source.canonical`: the extern with the same C function) is one of them, such as `Nat.ble`
and `Nat.beq`, which `BodyModule.checkCall` accepts at the first target of the call table
`module` named `f`. The canonical name is computed only when `f` itself is not in the
lists. The names are compared by the UTF-8 bytes of their components. -/
def BodyModule.contractCall
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match OwnedLocals.ofArguments arguments.toList with
      | some _ =>
          match module.targets.findIdx? fun target => Utf8.Name.bytesEq target.name name with
          | some index =>
              ((CallResultType.contractNames ++ Source.Model.narrowToNatNames).any
                  (Utf8.Name.bytesEq · name) ||
                (CallResultType.contractNames ++ Source.Model.narrowToNatNames).any
                  (Utf8.Name.bytesEq · (Source.canonical name))) &&
                module.checkCall profile P callee index declaration next
          | none => false
      | none => false
  | _ => false

/-- A call of a constant whose canonical name (`Source.canonical`) is a comparison of
`CallResultType.contractNames` or a conversion of `Source.Model.narrowToNatNames`, such as
`Nat.ble`, keeps the state and returns no heap reference, at any primitives whose calls are the
source model's: the source step of the constant is a step of its canonical name
(`Source.Model.Prim.toCanonical`), which keeps the state (`Source.Model.Prim.comparison_keeps`). -/
theorem comparisonCall_pure_of_canonical {primitives : Runtime.Primitives}
    (model : primitives.call = Source.Model.prims.call) {name : Name}
    (comparison :
      Source.canonical name ∈ CallResultType.contractNames ++ Source.Model.narrowToNatNames) :
    ∀ arguments state finalState result, primitives.call name arguments state finalState result →
      finalState = state ∧ ∀ address, result ≠ .heap address := by
  intro arguments state finalState result call
  rw [model] at call
  exact Source.Model.Prim.comparison_keeps comparison (Source.Model.Prim.toCanonical call)

/-- **A checked contract call is a `ContractLet`.** A `let` that passes
`BodyModule.contractCall` is a call of a comparison or a narrow `toNat` conversion, or of a constant
with the C function of one of them, on locals with
the target, lowering, parameter types and result types of `BodyModule.checkCall`, which keeps the
state and returns no heap reference, at any primitives whose calls are the source model's. -/
theorem BodyModule.contractCall_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {callee : GeneratedCallee program runtime} {declaration : LetDecl .impure}
    {next : Code .impure}
    (model : primitives.call = Source.Model.prims.call)
    (checked : module.contractCall profile P callee declaration next = true) :
    Nonempty
      (ContractLet program callee.directContext callee.lowered.function functions P primitives
        declaration next) := by
  unfold BodyModule.contractCall at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i ids idsFound
      split at checked
      · rename_i index _
        rw [Bool.and_eq_true] at checked
        obtain ⟨comparison, callChecked⟩ := checked
        have pure : ∀ arguments state finalState result,
            primitives.call name arguments state finalState result →
              finalState = state ∧ ∀ address, result ≠ .heap address := by
          rcases Bool.or_eq_true_iff.mp comparison with comparison | comparison
          · obtain ⟨found, found_mem, foundName⟩ := List.any_eq_true.mp comparison
            rw [(Utf8.Name.bytesEq_iff).mp foundName] at found_mem
            exact comparisonCall_pure model found_mem
          · obtain ⟨found, found_mem, foundName⟩ := List.any_eq_true.mp comparison
            rw [(Utf8.Name.bytesEq_iff).mp foundName] at found_mem
            exact comparisonCall_pure_of_canonical model found_mem
        have notTail := BodyModule.checkCall_isTailCall_eq_false callChecked
        have argumentsEq := OwnedLocals.eq_of_ofArguments idsFound
        refine BodyModule.checkCall_elim callChecked ?_ ?_
        · intro call parameterTypes _ resultChecked
          obtain ⟨rfl, rfl⟩ : name = call.name ∧ arguments = call.arguments := by
            have same := valueShape.symm.trans call.value_eq
            injection same with h1 h2
            exact ⟨h1, h2⟩
          exact ⟨{ ids, target := call.toCallLetTarget, notTail
                   callLowering := by
                     intro _ _ destination _ _ _ argumentsEmission argumentsLength
                       argumentsLowering fresh
                     exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
                       argumentsLowering fresh⟩
                   arguments_eq := argumentsEq
                   parameterTypes := CallParameterTypes.of_checkModule parameterTypes
                   resultTyped := fun _ _ _ result _ typed =>
                     CallResultType.of_checkModule resultChecked result typed
                   pure }⟩
        · intro call parameterTypes _ externCalls resultChecked
          obtain ⟨rfl, rfl⟩ : name = call.name ∧ arguments = call.arguments := by
            have same := valueShape.symm.trans call.value_eq
            injection same with h1 h2
            exact ⟨h1, h2⟩
          exact ⟨{ ids, target := call.toCallLetTarget, notTail
                   callLowering := by
                     intro _ _ destination _ _ _ argumentsEmission argumentsLength
                       argumentsLowering fresh
                     obtain rfl : _ = call.surfaceArguments :=
                       Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
                     exact ⟨_, _, call.lowering_setup destination argumentsLength
                       argumentsLowering fresh⟩
                   arguments_eq := argumentsEq
                   parameterTypes := CallParameterTypes.of_checkModule parameterTypes
                   resultTyped := fun _ _ _ _ step _ =>
                     CallResultType.of_checkExtern resultChecked externCalls
                       (Source.closedCall_prim step)
                   pure }⟩
      · cases checked
    · cases checked
  · cases checked

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
The claim of a body `code` of the declaration `declaration` that begins with contract calls and
goes on with a covered run, refined by the Clight function `function` of `program` at the
contract runtime `headerContractRuntime program entry entryHeap` of every entry world `entry` and
entry heap `entryHeap`, within the headroom `budget`: every terminating run of `code` in the source
model, entered with arguments of the parameter types bound in the frame `Source.Model.enter state`
at the covered fact of the owned parameters and a caller frame `frame`, is matched by the call of
`function` with the continuation `stop` from every caller world at the counts with room for
`headroom + budget`, where a new object of count `1` has that room too
(`1 + (headroom + budget) < 2 ^ 31`), whose memory the ghost `MpzGhost.withWord entry entryHeap`
ties to the source heap; the call returns a value related to the result, of the generated type of
the result type, in a world that extends the first, keeps its reserved blocks and has the counts
with room for `headroom`.
-/
def CoveredContractCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (budget : Nat) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (frame : List CertiLean.Runtime.Value) arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [declaration])))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    CoveredFact frame
        (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
          (declaration.params.toList.map (·.fvarId)))
        entryState →
    Exec
        (CertiLean.Runtime.model
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [declaration])))
        .empty entryState code (.returned result bodyState) →
    ∀ (headroom : Nat) (reserved : Block → Prop) (allocation : BlockAllocation)
      (memory : Memory.State) (argumentValues : List Value),
      AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection reserved
          allocation state memory →
      CountsReady (headroom + budget) allocation state memory →
      1 + (headroom + budget) < 2 ^ 31 →
      MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program (headerContractRuntime program entry entryHeap) memory
        (function.parameters.map Prod.snd) argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program (headerContractRuntime program entry entryHeap))
          (Clight1FunctionEntry program (headerContractRuntime program entry entryHeap))
          (.calling (.internal function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation Program.GeneratedMainInlineHeader.identifiers.projection reserved
          finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        CountsReady headroom finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

namespace Closing

namespace Input

variable {input : Input}

/--
**A body of contract calls before a covered run refines at the contract header, for all
programs.**

For an input evaluated with the inline-closure header (`inline`) whose `CalleeEntryReady` holds,
with the facts `body` of its body, linked with header-row functions (`links`) and the comparisons
of `selection`: if at every entry world and entry heap the body passes `checkCoveredContract` on
the owned parameters, with the contract call check `BodyModule.contractCall` of the call table
`module` under `BodyProfile.headerContract` and the covered check `checkCoveredBody` with no call
within `budget`, then `CoveredContractCallRefines` holds. The body is `CoveredContractReady` at
the tie of `MpzGhost.withWord entry entryHeap` (`checkCoveredContract_sound`): its covered run by
`checkCoveredBody_sound` at the facts of the profile (`BodyProfile.facts_of_covered`), its contract
calls by `BodyModule.contractCall_sound`, their refinement by
`CalleeEntryReady.countedPrimitivesRefineAt_fact`, its constructors by the constructor layer and
the setter header of the profile at the room of the caller's counts; the call is
`GeneratedCallee.coveredContractCallReturn`, with the tie carried to the entry state
(`MpzTied.of_preservesExistingBlocks`).
-/
theorem CalleeEntryReady.coveredContractCallRefines (inline : input.inlineClosure = true)
    (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers}
    (module : BodyModule input.program (input.contractFunctionsTied links selection false intIds))
    (fuel budget : Nat)
    (checked : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      checkCoveredContract input.directContext
        (module.contractCall
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap)))
        (fun owned code => checkCoveredBody input.directContext (fun _ _ => none) fuel budget
          owned code)
        fuel
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId)))
        input.code = true) :
    CoveredContractCallRefines input.program input.function input.declaration input.code
      budget := by
  intro entry entryHeap frame arguments state entryState result bodyState typed bound entryFact
    execution headroom reserved allocation memory argumentValues relation counts room tied valid
    related casted
  let callee :=
    ready.callee body input.program (headerContractRuntime input.program entry entryHeap)
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered
      (profile :=
        BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
          entryHeap)
      (decHeader := some ⟨EndToEnd.inlineDecrementHeader (input.inlineHeader_build_eq inline)⟩)
      rfl
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq]
    rfl
  have framed := MpzGhost.withWord_framed entry entryHeap
  have contractReady :=
    checkCoveredContract_sound (certified := input.programCertificate)
      (signatures := fun _ => none) (frame := frame) (finalHeadroom := headroom)
      (headroom := headroom + budget) (ghost := MpzGhost.withWord entry entryHeap) (entry := entry)
      (fun _ _ codeReady coveredChecked =>
        checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader lets
          ⟨⟨_, directContext_eq⟩, literals.1, literals.2⟩ constructors CoveredCallsChecked.none
          headroom codeReady coveredChecked)
      (fun owned =>
        ready.countedPrimitivesRefineAt_fact links linked
          (DataRuntimeIncludes.dataRuntime _ _ _).isScalar sliced framed (headroom + budget)
          (CoveredFact frame owned))
      (fun _ _ accepted => BodyModule.contractCall_sound rfl accepted)
      ⟨⟨_, directContext_eq⟩, literals.1, literals.2⟩
      ⟨includes, decrementRefinement, ⟨decrementHeader⟩⟩
      ⟨((BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
          entryHeap).constructorLayer.get rfl).down,
        ((BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
          entryHeap).setterHeader.get rfl).down, room⟩
      callee.returnTypesReady
      (checked entry entryHeap)
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact callee.coveredContractCallReturn rfl rfl
    (CoveredCallRuns.of_calls (signatures := fun _ => none) fun found => nomatch found) framed entry
    contractReady room typed bound
    entryFact execution reserved allocation memory argumentValues relation counts
    (fun _ _ extension preserved => by
      obtain ⟨entryExtension, ties⟩ :=
        tied.of_preservesExistingBlocks framed relation extension preserved
      exact ⟨entryExtension, boundHeap ▸ ties⟩)
    valid related casted

end Input

end Closing

end CertiLean.EndToEnd
