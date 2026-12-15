/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ClosureModuleAt
import CertiLeanTest.Closure.BodyReadyTo
import CertiLeanTest.Header.ApplyThen

/-!
# The module claim back to the closure blocks, at one recorded module with a closure callee

`Closing.Input.CalleeEntryReady.entryClosureCalleesRefinesAt` (`EndToEnd/Closing/ClosureModuleAt`)
gives the claim `ModuleEntryClosureCountedRefinesAt` of a body that calls members of its module
and callees whose bodies apply closures, at a call relation whose calls are counted runs of the
functions that a code map points to (`CalleesRun`), when the code map sends every function with a
partial application source function to the block of its emitted C function. This module gives
one instance of it with every premise discharged together, at the recorded module of
`pairApplied` (`CertiLeanTest.Header.ApplyCallees`): `pairApplied f a b c` calls the generated
`appliedTo f a`, whose body applies the closure `f`, then the generated `natPair` on the result,
and adds `b` and `c` by `UInt8.add`, which the header links to `lean_uint8_add`. Its closure map
`moduleFunctions` of `appliedTo` is not empty.

* `appliedTable`: the program of `pairApplied` holds `lean_inc` and `natIdFunction`
  (`NatIdTable`).
* `natId_identifier`: in the emitter context of `pairApplied`, every partial application source
  function of `natId` has the identifier `natIdIdentifier`.
* `appliedCode`: the code map that sends every function with a partial application source
  function to the block of its identifier, and every other name to a given value;
  `appliedCode_pointers`, it satisfies the code-map premise for every function, and
  `appliedCode_natId`, at the block of `natIdFunction` it sends `natId` there.
* `pairApplied_refinesAt`: the module claim at that code map and the matched applications of
  `natIdCall`, from `entryClosureCalleesRefinesAt` with the generated readiness facts of the
  members `natPair` and `natId`, of the closure callee `appliedTo` and of the body, the header
  link of `UInt8.add`, and `CalleesRun` by `NatIdTable.calleesRun`.
* `pairApplied_run`: the source run of the body from the state of `natIdClosure`, on the closure,
  the tagged `5` and two bytes: the closed call of `appliedTo`, whose body applies the closure
  (`natIdApplication`), the closed call of `natPair`, the primitive `UInt8.add`, the box of the
  sum and the pair.
* `pairApplied_steps`: from every memory, `lean_alloc_closure` of the pointer to the block of
  `natIdFunction` returns a fresh block, and the generated C function of `pairApplied`, called on
  the pointer to it, the tagged word of `5` and the two bytes, steps back to every caller frame
  with a value related to the result, with the counts of the final source state ready and its
  closure objects related to their blocks at `appliedCode`.

The results are about one generated program and one run: one example.
-/

namespace CertiLeanTest.Closure.ModuleAtRun

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLeanTest.Header.ApplyCallees
open CertiLeanTest.Header.ApplyThen (natIdClosure natIdApplication natIdClosure_closures
  pairPrimitives)

/-- The generated program of `pairApplied`. -/
noncomputable abbrev appliedProgram : CheckedProgram := pairApplied.certified.input.program

/-- The runtime of the claim of `pairApplied`: the closure applications over the dispatcher. -/
noncomputable abbrev appliedRuntime : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend appliedProgram (dispatcher appliedProgram)

/-- The arities of the partial applications in the claim of `pairApplied`: those of the
declarations of its module. -/
noncomputable abbrev appliedGlobals : CertiLean.GlobalInfo :=
  CertiLean.GlobalInfo.ofDecls
    [pairApplied.certified.declaration,
      pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.appliedTo.input.declaration,
      pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input.declaration,
      pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input.declaration]

/-- The declarations whose calls the claim of `pairApplied` closes: the members `natPair` and
`natId`, then the closure callee `appliedTo`. -/
noncomputable abbrev appliedModule : List (Decl .impure) :=
  List.map Closing.Input.declaration
    ([pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input,
        pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input] ++
      [pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.appliedTo.input])

set_option maxRecDepth 65536 in
/-- The generated program of `pairApplied` satisfies `NatIdTable`: its definition names are
distinct, and it holds `lean_inc` from the LP64 header and the generated `natIdFunction`. -/
theorem appliedTable : NatIdTable appliedProgram :=
  ⟨pairApplied.certified.input.programCertificate.definitionNamesNodup,
    header_member% pairApplied "lean_inc" leanIncDefinition,
    lowered_member% natId in pairApplied⟩

set_option maxRecDepth 65536 in
/-- In the emitter context of `pairApplied`, every partial application source function of `natId`
has the identifier `natIdIdentifier`: the context resolves `natId` to function facts whose C name
the LP64 context names by it. -/
theorem natId_identifier {info : Direct.FunctionInfo}
    (source :
      CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
        pairApplied.certified.input.directContext LP64ClightContext.context ``natId info) :
    source.identifier = natIdIdentifier := by
  have resolved :
      (match Direct.requireFunction pairApplied.certified.input.directContext ``natId with
        | .ok info => LP64ClightContext.context.identifier info.cName
        | .error _ => none) = some natIdIdentifier := by
    decide +kernel
  rw [source.requireFunctionEmission] at resolved
  exact Option.some.inj (source.identifierResolution.symm.trans resolved)

open Classical in
/-- The code map that sends every function with a partial application source function in the
emitter context of `pairApplied` to the block of its identifier in the program of `pairApplied`,
and every other name to `fallback`. -/
noncomputable def appliedCode (fallback : Value) : Name → Value := fun f =>
  if found :
      ∃ info, ∃ source :
        CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
          pairApplied.certified.input.directContext LP64ClightContext.context f info,
        ∃ block, (clightModel appliedProgram appliedRuntime).findSymbol source.identifier =
          some block then
    .pointer found.choose_spec.choose_spec.choose Offset.zero
  else fallback

/-- `appliedCode` sends every function with a partial application source function to the block
of its identifier: every two such source functions have one identifier
(`BodyReadyTo.identifier_eq`). -/
theorem appliedCode_pointers {fallback : Value} {f : Name} {info : Direct.FunctionInfo}
    (source :
      CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
        pairApplied.certified.input.directContext LP64ClightContext.context f info)
    (block : Block)
    (found : (clightModel appliedProgram appliedRuntime).findSymbol source.identifier =
      some block) :
    appliedCode fallback f = .pointer block Offset.zero := by
  have exists_source :
      ∃ info, ∃ source :
        CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
          pairApplied.certified.input.directContext LP64ClightContext.context f info,
        ∃ block, (clightModel appliedProgram appliedRuntime).findSymbol source.identifier =
          some block :=
    ⟨info, source, block, found⟩
  have chosen :
      ∀ {other : Block},
        (clightModel appliedProgram appliedRuntime).findSymbol
            exists_source.choose_spec.choose.identifier = some other → other = block := by
    intro other lookup
    rw [CertiLeanTest.Closure.BodyReadyTo.identifier_eq _ source, found] at lookup
    exact (Option.some.inj lookup).symm
  unfold appliedCode
  rw [dite_eq_left exists_source, chosen exists_source.choose_spec.choose_spec.choose_spec]

set_option maxRecDepth 65536 in
/-- At the block of `natIdFunction`, `appliedCode` sends `natId` to it: every partial application
source function of `natId` names it (`natId_identifier`). -/
theorem appliedCode_natId {block : Block}
    (symbol :
      (clightModel appliedProgram (dispatcher appliedProgram)).findSymbol natIdIdentifier =
        some block) :
    appliedCode (.pointer block Offset.zero) ``natId = .pointer block Offset.zero := by
  by_cases found :
      ∃ info, ∃ source :
        CertiLean.EmitC.Simulation.PartialApplicationSourceFunction
          pairApplied.certified.input.directContext LP64ClightContext.context ``natId info,
        ∃ block, (clightModel appliedProgram appliedRuntime).findSymbol source.identifier =
          some block
  · obtain ⟨_, source, -⟩ := found
    exact appliedCode_pointers source block (by rw [natId_identifier source]; exact symbol)
  · unfold appliedCode
    rw [dite_eq_right_of_eq_false (eq_false found)]

/-- **The module claim back to the closure blocks, at the module of `pairApplied`.** For the block
of `natIdFunction`, the claim `ModuleEntryClosureCountedRefinesAt` of the body of `pairApplied`
holds at the code map `appliedCode` and the matched applications of `natIdCall`: it is
`entryClosureCalleesRefinesAt` with the generated facts of the module (the members `natPair` and
`natId`, the closure callee `appliedTo` at its function map, the body), the header link of
`UInt8.add`, `CalleesRun` by `NatIdTable.calleesRun` at `appliedCode_natId`, the calls of
`natIdCall`, which keep the state and return objects, and the code-map premise
`appliedCode_pointers`. -/
theorem pairApplied_refinesAt {block : Block}
    (symbol :
      (clightModel appliedProgram (dispatcher appliedProgram)).findSymbol natIdIdentifier =
        some block) :
    ModuleEntryClosureCountedRefinesAt appliedProgram appliedRuntime dispatcherIds appliedGlobals
      appliedModule pairApplied.certified.input.function pairApplied.certified.input.declaration
      pairApplied.certified.input.code (appliedCode (.pointer block Offset.zero))
      (MatchedApplyClosure natIdCall) :=
  Closing.Input.CalleeEntryReady.entryClosureCalleesRefinesAt
    pairApplied.certified.ready.toCalleeEntryReady pairApplied.certified.ready.calleeBody
    pairApplied.certified.links
    (Header.externLinks_of_headerLinks
      (Header.headerLinks_cons
        (Header.HeaderLink.of_headerFunctions LP64ClightContext.sourceIdentifier_injective rfl)
        Header.headerLinks_nil))
    (appliedTable.calleesRun dispatcherIds symbol (appliedCode_natId symbol))
    (by rintro _ _ _ _ _ ⟨-, rfl, -⟩ _; rfl)
    (by rintro _ _ _ _ _ ⟨-, -, _, -, -, rfl⟩; trivial)
    (fun source => appliedCode_pointers source)
    (List.forall_mem_cons.mpr
      ⟨⟨pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.ready.callee
          appliedProgram appliedRuntime, rfl, rfl, rfl,
        pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.body_ready⟩,
      List.forall_mem_cons.mpr
        ⟨⟨pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.ready.callee
            appliedProgram appliedRuntime, rfl, rfl, rfl,
          pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.body_ready⟩,
        List.forall_mem_nil _⟩⟩)
    (List.forall_mem_cons.mpr
      ⟨⟨pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.appliedTo.ready.callee
          appliedProgram appliedRuntime, rfl, rfl, rfl,
        pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.appliedTo.body_ready⟩,
      List.forall_mem_nil _⟩)
    (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) pairApplied.certified.body_ready

/-- The source arguments of the run of `pairApplied`: the closure of `natIdClosure`, the tagged
`5` and the bytes `b` and `c`. -/
abbrev appliedArguments (b c : UInt8) : List CertiLean.Runtime.Value :=
  [natIdClosure.2, .tagged 5, .scalar (.uint8 b), .scalar (.uint8 c)]

/-- The arguments of `appliedArguments` have the parameter types of the body of `pairApplied`. -/
theorem pairApplied_typed (b c : UInt8) :
    ParametersTyped pairApplied.certified.input.declaration.params.toList (appliedArguments b c) :=
  .cons (.heap 0 _ rfl) (.cons (.tagged 5 _ rfl)
    (.cons (.scalar (.uint8 b)) (.cons (.scalar (.uint8 c)) .nil)))

/-- The model of the claim of `pairApplied`: the applications `MatchedApplyClosure natIdCall`, the
partial applications at `appliedGlobals` and the calls of `appliedModule` closed. -/
noncomputable abbrev appliedModel : CertiLean.RuntimeModel :=
  CertiLean.Runtime.model (pairPrimitives.closeCallsAt appliedGlobals appliedModule)

set_option maxRecDepth 65536 in
/-- **A terminating source run through the closure callee and the linked primitive.** Entered with
the arguments of `appliedArguments` in the frame of the state of `natIdClosure`, the body of
`pairApplied` returns the pair at address 2: the closed call of `appliedTo`, whose body applies
the closure (`natIdApplication`), the closed call of `natPair`, whose body makes the closed call
of `natId` and allocates the pair at address 1, the primitive `UInt8.add` (its header row), the
box of the sum and the pair. -/
theorem pairApplied_run (b c : UInt8) :
    ∃ entryState bodyState,
      CertiLean.bindParams appliedModel pairApplied.certified.input.declaration.params.toList
          (appliedArguments b c) (CertiLean.Source.Model.enter natIdClosure.1) =
        some entryState ∧
      CertiLean.Exec appliedModel .empty entryState pairApplied.certified.input.code
        (.returned (.heap 2) bodyState) :=
  ⟨_, _, rfl,
    .letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (CertiLean.Source.closedCall_body
        (rt := CertiLean.Runtime.model (pairPrimitives.withPartialApply appliedGlobals))
        (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
        (leave := CertiLean.Source.Model.leave) (P := appliedModule)
        (d := pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.appliedTo.input
          |>.declaration)
        (.tail _ (.tail _ (.head _))) rfl rfl
        (.letStep (.closureApply rfl (.cons (.fvar rfl) .nil) (natIdApplication _ rfl))
          (.return rfl))))
    (.letStep (.fullApply (.cons (.fvar rfl) .nil)
      (CertiLean.Source.closedCall_body
        (rt := CertiLean.Runtime.model (pairPrimitives.withPartialApply appliedGlobals))
        (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
        (leave := CertiLean.Source.Model.leave) (P := appliedModule)
        (d := pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natPair.input
          |>.declaration)
        (.head _) rfl rfl
        (.letStep (.fullApply (.cons (.fvar rfl) .nil)
          (CertiLean.Source.closedCall_body
            (rt := CertiLean.Runtime.model (pairPrimitives.withPartialApply appliedGlobals))
            (prim := pairPrimitives.call) (enter := CertiLean.Source.Model.enter)
            (leave := CertiLean.Source.Model.leave) (P := appliedModule)
            (d := pairApplied.certified.callee.CertiLeanTest.Header.ApplyCallees.natId.input
              |>.declaration)
            (.tail _ (.head _)) rfl rfl
            (.increment rfl (CertiLean.Runtime.Increment.taggedChecked _ _ _) (.return rfl))))
          (.letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl)
            (.return rfl)))))
    (.letStep (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil))
      (CertiLean.Source.closedCall_prim (.row rfl)))
    (.letStep (.box rfl CertiLean.Runtime.BoxEvaluation.uint8)
    (.letStep (.constructor (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl)
      (.return rfl)))))⟩

/-- **The generated C of `pairApplied` runs on a closure that `lean_alloc_closure` builds, back to
the closure blocks.** In the generated program of `pairApplied` there is a block that names
`natIdFunction`, and from every memory `memory`: `lean_alloc_closure` of the pointer to that block
at arity 1 without fixed arguments returns the fresh block `memory.nextBlock` (no
`lean_closure_set` follows), and in the resulting memory, for every caller frame, the call of the
generated function of `pairApplied` on the pointer to the fresh block, the tagged word of `5` and
the words of `b` and `c` steps back to the caller's frame with a value related to the pair at
address 2 in a later world, whose memory has the counts of the final source state and relates its
closure objects to their blocks at `appliedCode`. The premises of `pairApplied_refinesAt` at the
run `pairApplied_run` hold there: the entry world of `memory` extended by the closure block
relates the source state of `natIdClosure` to it, its heap holds closures only, so the counts
are ready, the pointer represents the closure, the words represent the tagged `5` and the bytes,
and the casts to the parameter types fix them. -/
theorem pairApplied_steps (b c : UInt8) :
    ∃ block,
      (clightModel appliedProgram (dispatcher appliedProgram)).findSymbol natIdIdentifier =
        some block ∧
      ∀ memory : Memory.State, ∃ allocatedMemory closureMemory,
        appliedRuntime.externalCall
            (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
            [.pointer block Offset.zero, constructorNaturalValue 1, constructorNaturalValue 0]
            memory appliedRuntime.emptyTrace (.pointer memory.nextBlock Offset.zero)
            allocatedMemory ∧
          ClosureRuntimeLayer.SetterCalls appliedRuntime memory.nextBlock 0 [] allocatedMemory
            closureMemory ∧
          ∀ (caller : Clight.Function)
            (callerLocals : ClightSemantics.LocalEnvironment (clightModel appliedProgram appliedRuntime))
            (callerTemps : ClightSemantics.TempEnvironment (clightModel appliedProgram appliedRuntime))
            (continuation : ClightSemantics.Continuation (clightModel appliedProgram appliedRuntime))
            (temporary : Clight.Ident),
            ∃ resultValue finalMemory, ∃ finalAllocation : BlockAllocation, ∃ traces finalState,
              ClightSemantics.Steps (clightModel appliedProgram appliedRuntime)
                (Clight1FunctionEntry appliedProgram appliedRuntime)
                (.calling (.internal pairApplied.certified.input.function)
                  [.pointer memory.nextBlock Offset.zero, .long (taggedWord 5), .int b.toUInt32,
                    .int c.toUInt32]
                  (.call (some temporary) caller callerLocals callerTemps continuation)
                  closureMemory)
                traces
                (.executing caller .skip continuation callerLocals
                  (callerTemps.set temporary resultValue) finalMemory) ∧
              finalAllocation.ValueRelation (.heap 2) resultValue ∧
              CountsReady 0 finalAllocation finalState finalMemory ∧
              EmbeddedClosureHeapRelation finalAllocation.embedding
                (appliedCode (.pointer block Offset.zero)) finalState.heap finalMemory := by
  obtain ⟨block, symbol, -⟩ := appliedTable.symbol
  refine ⟨block, symbol, fun memory => ?_⟩
  have codePointer := appliedCode_natId symbol
  have emptyClosures :
      EmbeddedClosureHeapRelation (BlockAllocation.entry memory.nextBlock).embedding
        (appliedCode (.pointer block Offset.zero)) CertiLean.Runtime.State.empty.heap memory := by
    intro address object function arity fixedArgs lookup
    exact absurd lookup (by simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty])
  obtain ⟨allocatedMemory, closureMemory, allocated, set, relation, closures, -, pointer⟩ :=
    ((closureRuntimeIncludes_dispatcher appliedProgram).lift
        (ClosureApplicationRuntimeLayer.Call appliedProgram
          (dispatcher appliedProgram))).stateRelation_of_initialization
      (function := ``natId) (arity := 1) (fixedArgs := []) (targets := [])
      (GeneratedFunctionStateRelation.ofEmptyHeap (ids := dispatcherIds)
        (composites := appliedProgram.composites)
        (locals := ClightSemantics.emptyLocalEnvironment
          (clightModel appliedProgram appliedRuntime))
        rfl rfl
        { blockValid := fun lookup => by cases lookup
          rangeFreeable := fun lookup => by cases lookup
          scalarWritable := fun lookup => by cases lookup
          arrayElementWritable := fun lookup => by cases lookup })
      emptyClosures (by decide) (by decide) codePointer rfl (by simp) (fun _ found => by cases found)
  rw [codePointer] at allocated
  refine ⟨allocatedMemory, closureMemory, allocated, set,
    fun caller callerLocals callerTemps continuation temporary => ?_⟩
  have casted :
      ArgumentsCasted appliedProgram appliedRuntime closureMemory
        (pairApplied.certified.input.function.parameters.map Prod.snd)
        [.pointer memory.nextBlock Offset.zero, .long (taggedWord 5), .int b.toUInt32,
          .int c.toUInt32] := by
    show ArgumentsCasted _ _ closureMemory
      [CertiLean.EndToEnd.objectType, CertiLean.EndToEnd.objectType, ScalarClight.uint8Type,
        ScalarClight.uint8Type] _
    exact
      .cons
        (Scalar.cast_canonical (Memory.scalarContext appliedProgram.composites)
          (memory := closureMemory)
          (show Scalar.CanonicalFor CertiLean.EndToEnd.objectType
              (.pointer memory.nextBlock Offset.zero) from trivial))
        (.cons
          (Scalar.cast_canonical (Memory.scalarContext appliedProgram.composites)
            (memory := closureMemory)
            (show Scalar.CanonicalFor CertiLean.EndToEnd.objectType
                (.long (taggedWord 5)) from trivial))
          (.cons
            (Scalar.cast_canonical (Memory.scalarContext appliedProgram.composites)
              (memory := closureMemory)
              (show Scalar.CanonicalFor ScalarClight.uint8Type (.int b.toUInt32) by
                simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend,
                  ScalarClight.uint8Type]))
            (.cons
              (Scalar.cast_canonical (Memory.scalarContext appliedProgram.composites)
                (memory := closureMemory)
                (show Scalar.CanonicalFor ScalarClight.uint8Type (.int c.toUInt32) by
                  simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend,
                    ScalarClight.uint8Type]))
              .nil)))
  obtain ⟨entryState, bodyState, bound, run⟩ := pairApplied_run b c
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, -, -, -, ⟨counts, final⟩,
      related, -⟩ :=
    pairApplied_refinesAt symbol (appliedArguments b c) natIdClosure.1 entryState (.heap 2)
      bodyState (pairApplied_typed b c) bound run _ _ closureMemory _ caller callerLocals
      callerTemps continuation temporary relation.runtime
      ⟨closures.countsReady natIdClosure_closures, closures⟩
      (fun _ ⟨_, _, found⟩ => by cases found)
      (.cons pointer (.cons ⟨.tagged 5 (by decide), trivial⟩
        (.cons ⟨.uint8 b, trivial⟩ (.cons ⟨.uint8 c, trivial⟩ .nil))))
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, _, steps, related, counts, final⟩

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms appliedTable natId_identifier appliedCode_pointers appliedCode_natId
  pairApplied_refinesAt pairApplied_typed pairApplied_run pairApplied_steps appliedCode

end CertiLeanTest.Closure.ModuleAtRun
