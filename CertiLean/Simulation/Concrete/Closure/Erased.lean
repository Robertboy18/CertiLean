/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Closure.Let
import CertiLean.Simulation.Concrete.Call.Arguments

/-!
# The setter entry of an erased argument of a partial application

`ConstructorCorrespondence.emitClosureSetEntry` emits `lean_closure_set(x, i, lean_box(0));` for
an erased fixed argument `◾` of `let x := pap f ys`; ToClight lowers its box call into a fresh
temporary `t` (`lowerExpr_boxCall_zero`), so the entry's setup is `t = lean_box(0);` and its
lowered argument is `t`:

* `ClosureSetArgumentsLowering.cons_erased`: the lowering of the arguments of the setter
  statements continues over an erased entry from the final state of the fresh temporary;
* `erasedSetupSteps`: the setup `t = lean_box(0);` of an erased entry runs under every caller and
  continuation when its box call runs (`clight1BoxErasedCallRuns`), the `setup` field of a
  `PapSetterRuns.cons` at the function entry `Clight1FunctionEntry program runtime`;
* `clight1BoxZeroCallRuns`: the call `t = lean_box(0);` runs from any temporaries and memory to `t`
  bound to `.long 1` in a memory that preserves the blocks of the one before it, with no state
  relation; `clight1BoxSetupRuns`: hence the setup of an erased entry runs that way at
  `Clight1FunctionEntry program runtime` for every temporary;
* `exists_papSetterRuns_of_boxSetup`: the setter statements of a list of entries that are
  variables, temporaries or erased arguments have a `PapSetterRuns` with the setup `setupOf`,
  given runs of the box setups; the closure stores are tracked in a virtual memory (the
  `closureSetMemory` chain) whose blocks the actual memory preserves, since every box call
  allocates and frees a frame;
* `exists_papSetterRuns_of_boxSetup_zipIdx`, `exists_papSetterRuns_of_boxSetup_of_assign`,
  `exists_papSetterRuns_of_boxSetup_of_papAllocationExecution`: the same for the entries of
  `lowerClosureSetEntries_zipIdx`, after the allocator call and the assignment of the fresh closure,
  and after a `PapAllocationExecution`, as `exists_papSetterRuns_zipIdx`,
  `exists_papSetterRuns_of_assign` and `exists_papSetterRuns_of_papAllocationExecution` without
  setup;
* `stateRelation_of_papLetMemoryRun_of_preserves`: the state relation after the memory run of a
  pap, transported from the virtual memory of the setter stores to an actual memory that preserves
  its blocks;
* `valueRelation_erased_long_one`, `AllocationRemainingFVarReads.papSetterArguments_of_erased`: the
  erased value is related to `.long 1`, and the reads of the arguments of a pap whose arguments are
  object variables or erased: per position, a variable read that lowers in every state with the same
  locals, or an erased argument emitted as `lean_box(0)` with target value `.long 1`;
* `erasedBoxSetup`, `ClosureSetArgumentsLowering.of_erased`: the setup `t = lean_box(0);` of an
  entry lowered to a temporary `t`, and the lowering of the arguments of the setter statements of
  entries that are erased or variables, each erased one into the fresh temporary of its state;
* `papSetterLowering_of_erased`: hence, from the reads of `papSetterArguments_of_erased`, the
  lowering of the setter statements of `surfaceArguments.zipIdx.zip loweredArguments` from any state
  with the same locals, each lowered argument the variable of its binding or the fresh temporary of
  its box call;
* `papSetterEntries_of_erased`, `exists_papSetterRuns_of_erased_of_papAllocationExecution`: those
  entries meet the premise of `exists_papSetterRuns_of_boxSetup_of_papAllocationExecution`, hence
  the setter runs of the pap at `Clight1FunctionEntry program runtime` from a resolved `lean_box`;
* `EvalArgs.getElem?_erased`: the source value at an erased position is the erased value (the
  premise `erasedValues` of `papSetterArguments_of_erased`);
* `LetLocal.lowerPapSetterTarget_of_locals`, `PapLetLowering.setterLowering_of_erased`: the
  setter target lowers in every state with the locals of the let (the premise `targetLowering` of
  `papSetterLowering_of_erased`), and the setter statements of a `PapLetLowering` lower over such
  a `ClosureSetArgumentsLowering` to the setter calls, each after its setup
  `erasedBoxSetup boxHeader`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/--
The arguments of the setter statements lower one after another over an erased entry
`((lean_box(0), index), t)`, for the fresh temporary `t` of `fresh` at `state`, whose setup is the
box call `t = lean_box(0);`, when the target lowers at `state` and the remaining entries lower from
the final state of `fresh`.
-/
theorem _root_.CertiLean.EmitC.Simulation.ClosureSetArgumentsLowering.cons_erased
    {directContext : Direct.Context}
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader)
    {zeroExpression : Surface.Expr}
    (zeroEmission : Direct.natLiteral directContext 0 = .ok zeroExpression)
    {state finalState : ToClight.State}
    {target : Surface.Expr} {targetClight : Clight.Expr}
    {setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement}
    (targetLowering :
      (ToClight.lowerExpr LP64ClightContext.context target).run state =
        .ok ({ setup := [], value := targetClight }, state))
    (fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context state
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    {index : Nat} {entries : List ((Surface.Expr × Nat) × Clight.Expr)}
    (setupOf_erased :
      setupOf
          ((Direct.boxCall zeroExpression, index),
            .tempVariable fresh.identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) =
        [.call (some fresh.identifier) (Clight1.Box.functionExpression boxHeader)
          [emittedNatLiteralClightExpr LP64ClightContext.context 0]])
    (rest :
      ClosureSetArgumentsLowering LP64ClightContext.context target targetClight setupOf
        fresh.finalState entries finalState) :
    ClosureSetArgumentsLowering LP64ClightContext.context target targetClight setupOf state
      (((Direct.boxCall zeroExpression, index),
          .tempVariable fresh.identifier
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :: entries)
      finalState :=
  .cons targetLowering
    (by
      rw [setupOf_erased]
      exact lowerExpr_boxCall_zero compatibility boxHeader zeroEmission fresh)
    rest

/--
The setup `t = lean_box(0);` of an erased entry, as a one-statement sequence, runs under every
caller and continuation from `temps` and `memory` to `finalTemps` and `callMemory` at the function
entry `Clight1FunctionEntry program runtime`, when its box call runs there under every caller.
-/
theorem erasedSetupSteps
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader)
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps finalTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory callMemory : Memory.State}
    {temporary : Clight.Ident}
    (boxRuns :
      ∀ caller : Clight.Function,
        StatementRuns program runtime caller locals
          (.call (some temporary) (Clight1.Box.functionExpression boxHeader)
            [emittedNatLiteralClightExpr LP64ClightContext.context 0])
          temps memory finalTemps callMemory) :
    ∀ (caller : Clight.Function)
      (continuation : ClightSemantics.Continuation (clightModel program runtime)),
      ∃ traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.executing caller
            (Clight.Statement.makeSeq
              [.call (some temporary) (Clight1.Box.functionExpression boxHeader)
                [emittedNatLiteralClightExpr LP64ClightContext.context 0]])
            continuation locals temps memory)
          traces
          (.executing caller .skip continuation locals finalTemps callMemory) :=
  fun caller => StatementRuns.sequence StatementRuns.skip (boxRuns caller)


/--
In the concrete Clight model of `program`, the call `t = lean_box(0);` of the resolved internal
function `lean_box` runs under every caller from `temps` and `memory` to `t` bound to the boxed
scalar `1` and a memory `callMemory` that preserves the blocks of `memory`; unlike
`clight1BoxErasedCallRuns`, no state relation is assumed or produced.
-/
theorem clight1BoxZeroCallRuns
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    (target :
      Clight1.BoxCallExecution.ResolvedTarget (clightModel program runtime) locals temps memory
        LP64ClightContext.context header)
    (result : Clight.Ident) :
    ∃ callMemory,
      (∀ caller : Clight.Function,
        StatementRuns program runtime caller locals
          (.call (some result) (Clight1.Box.functionExpression header)
            [emittedNatLiteralClightExpr LP64ClightContext.context 0])
          temps memory (temps.set result (.long Word64.one)) callMemory) ∧
      memory.PreservesExistingBlocks callMemory := by
  obtain ⟨arguments⟩ :=
    BoxExecution.argumentExecutes (targetLocals := locals) (targetTemps := temps)
      (memory := memory) (clight1BoxZeroLiteralSizeCastAvailable program runtime)
  have argument_eq := boxZeroArgument_eq arguments
  obtain ⟨callMemory, ⟨body⟩, preservation⟩ :=
    clight1BoxZeroExecution_nonempty program runtime header.ids memory
  rw [← argument_eq] at body
  have findFunction :
      (clightModel program runtime).findFunction target.target.functionValue =
        some (.internal (Clight1.BoxHeader.boxFunction LP64ClightContext.context header.ids)) := by
    rw [target.target.findFunction, target.calledFunction_eq]
  refine ⟨callMemory, ?_, preservation⟩
  intro caller continuation
  exact ⟨_, .cons
    (ClightSemantics.Step.call target.target.classify target.target.evaluateFunction
      arguments.evaluates findFunction
      (Clight1.InitializationHeader.boxFunction_type LP64ClightContext.context header.ids))
    (body.steps caller result locals temps continuation)⟩

/--
At the function entry `Clight1FunctionEntry program runtime`, when `lean_box` resolves from every
temporaries and memory, the setup `t = lean_box(0);` of an erased entry, for any temporary `t`,
runs under every caller and continuation to `t` bound to the boxed scalar `1` and a memory that
preserves the blocks of the memory before it: the `boxRuns` hypothesis of
`exists_papSetterRuns_of_boxSetup`.
-/
theorem clight1BoxSetupRuns
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (target :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        Clight1.BoxCallExecution.ResolvedTarget (clightModel program runtime) locals temps
          memory LP64ClightContext.context header)
    (temporary : Clight.Ident)
    (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
    (memory : Memory.State) :
    ∃ callMemory,
      memory.PreservesExistingBlocks callMemory ∧
        ∀ (caller : Clight.Function)
          (continuation : ClightSemantics.Continuation (clightModel program runtime)),
          ∃ traces,
            ClightSemantics.Steps (clightModel program runtime)
              (Clight1FunctionEntry program runtime)
              (.executing caller
                (Clight.Statement.makeSeq
                  [.call (some temporary) (Clight1.Box.functionExpression header)
                    [emittedNatLiteralClightExpr LP64ClightContext.context 0]])
                continuation locals temps memory)
              traces
              (.executing caller .skip continuation locals
                (temps.set temporary (.long Word64.one)) callMemory) := by
  obtain ⟨callMemory, runs, preservation⟩ :=
    clight1BoxZeroCallRuns program runtime header (target temps memory) temporary
  exact ⟨callMemory, preservation, erasedSetupSteps header runs⟩

/--
In the concrete Clight model of `program`, for a runtime that includes the closure layer, the
lowered setter statements of `lowered` on the target variable `x` of type `lean_object *`, each
after its setup `setupOf entry`, have a `PapSetterRuns` at the function entry `functionEntry` from
`temps` and `memory` to some `finalTemps` and `finalMemory`, where `finalMemory` preserves the
blocks of the memory `finalVirtual` of `closureSetMemory closureBlock index values virtual`, for a
list `values` with one value per entry of `lowered` and a memory `virtual` whose blocks `memory`
preserves, provided:
every box setup `boxStatement t` for `t ∈ boxTemps` runs at `functionEntry` from any temporaries
and memory to `t` bound to `.long 1` in a memory that preserves the blocks of the one before it
(`clight1BoxSetupRuns` at `Clight1FunctionEntry`);
the indices of `lowered` are `index, index + 1, …` with `index + lowered.length ≤ numFixed`; the
block `closureBlock` of `virtual` reads as a closure with `numFixed` fixed arguments whose slots
are writable; `x` reads the pointer to `closureBlock`; both blocks are valid in `virtual`; and each
entry is either an entry without setup whose argument holds the value at the same position of
`values`, a pointer or a 64-bit integer, as a `lean_object *` variable of the frame outside
`closureBlock`, valid in `virtual`, that reads it in `virtual`, or as a `lean_object *` temporary
outside `boxTemps` bound to it in `temps`; or an erased entry, whose setup is `boxStatement t` for
some `t ∈ boxTemps`, whose argument is the temporary `t` and whose value is `.long 1`.
-/
theorem exists_papSetterRuns_of_boxSetup
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (setting : Closure.PapSetterSetting certified program runtime header function locals)
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {boxStatement : Clight.Ident → Clight.Statement}
    {boxTemps : List Clight.Ident}
    (boxRuns :
      ∀ temporary, temporary ∈ boxTemps →
        ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (memory : Memory.State),
          ∃ callMemory,
            memory.PreservesExistingBlocks callMemory ∧
              ∀ (caller : Clight.Function)
                (continuation : ClightSemantics.Continuation (clightModel program runtime)),
                ∃ traces,
                  ClightSemantics.Steps (clightModel program runtime) functionEntry
                    (.executing caller (Clight.Statement.makeSeq [boxStatement temporary])
                      continuation locals temps memory)
                    traces
                    (.executing caller .skip continuation locals
                      (temps.set temporary (.long Word64.one)) callMemory))
    {setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement}
    {targetIdentifier : Clight.Ident}
    {targetBlock closureBlock : Block}
    {numFixed : Nat}
    (targetLookup :
      locals targetIdentifier =
        some (targetBlock, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (targetDifferent : targetBlock ≠ closureBlock) :
    ∀ {lowered : List ((Surface.Expr × Nat) × Clight.Expr)} {values : List Value} {index : Nat}
      {virtual memory : Memory.State}
      {temps : ClightSemantics.TempEnvironment (clightModel program runtime)},
      lowered.map (fun entry => entry.1.2) = List.range' index lowered.length →
      index + lowered.length ≤ numFixed →
      Closure.ClosureHeaderRead virtual closureBlock numFixed →
      (∀ position, position < lowered.length →
        virtual.validAccess .int64 closureBlock (closureArgumentOffset (index + position))
          .writable = true) →
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) virtual targetBlock
          Offset.zero .full =
        some (.pointer closureBlock Offset.zero) →
      virtual.validBlock closureBlock →
      virtual.validBlock targetBlock →
      virtual.PreservesExistingBlocks memory →
      values.length = lowered.length →
      (∀ entry value, (entry, value) ∈ lowered.zip values →
        (((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
              ∃ bits, value = .long bits) ∧
            setupOf entry = [] ∧
            ((∃ identifier block,
                entry.2 = .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  locals identifier =
                    some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  block ≠ closureBlock ∧
                  virtual.validBlock block ∧
                  Memory.dereferenceLocation
                      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
                      virtual block Offset.zero .full =
                    some value) ∨
              ∃ identifier,
                entry.2 = .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  identifier ∉ boxTemps ∧
                  temps identifier = some value)) ∨
          ∃ temporary,
            temporary ∈ boxTemps ∧
              setupOf entry = [boxStatement temporary] ∧
              entry.2 = .tempVariable temporary
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              value = .long Word64.one) →
      ∃ finalVirtual finalTemps finalMemory,
        closureSetMemory closureBlock index values virtual = some finalVirtual ∧
          finalVirtual.PreservesExistingBlocks finalMemory ∧
          Nonempty
            (PapSetterRuns header
              (.variable targetIdentifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
              setupOf functionEntry
              locals lowered temps memory finalTemps finalMemory) := by
  intro lowered
  induction lowered with
  | nil =>
      intro values index virtual memory temps _ _ _ _ _ _ _ preservation valuesLength _
      cases values with
      | nil => exact ⟨virtual, temps, memory, rfl, preservation, ⟨.nil temps memory⟩⟩
      | cons _ _ => simp at valuesLength
  | cons entry entries ih =>
      intro values index virtual memory temps indices fits closure writable targetRead
        closureValid targetValid preservation valuesLength arguments
      cases values with
      | nil => simp at valuesLength
      | cons value values =>
      obtain ⟨⟨surface, entryIndex⟩, argumentClight⟩ := entry
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at indices
      obtain ⟨indexEq, restIndices⟩ := indices
      subst indexEq
      have head := arguments _ _ (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
      obtain ⟨setupTemps, setupMemory, setupSteps, setupPreservation, setupTempsEq, evaluation,
          argumentType, shape⟩ :
          ∃ (setupTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
            (setupMemory : Memory.State),
            (∀ (caller : Clight.Function)
              (continuation : ClightSemantics.Continuation (clightModel program runtime)),
              ∃ traces,
                ClightSemantics.Steps (clightModel program runtime) functionEntry
                  (.executing caller
                    (Clight.Statement.makeSeq (setupOf ((surface, entryIndex), argumentClight)))
                    continuation locals temps memory)
                  traces
                  (.executing caller .skip continuation locals setupTemps setupMemory)) ∧
            virtual.PreservesExistingBlocks setupMemory ∧
            (∀ identifier, identifier ∉ boxTemps → setupTemps identifier = temps identifier) ∧
            ClightSemantics.EvalExpr (clightModel program runtime) locals setupTemps setupMemory
              argumentClight value ∧
            argumentClight.typeOf =
                RuntimeHeaderClight.objectPointerType LP64ClightContext.context ∧
            ((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
              ∃ bits, value = .long bits) := by
        rcases head with ⟨shape, setupEq, argument⟩ |
            ⟨temporary, member, setupEq, argumentEq, valueEq⟩
        · refine ⟨temps, memory, ?_, preservation, fun _ _ => rfl, ?_⟩
          · intro caller continuation
            rw [setupEq]
            exact ⟨[], .refl _⟩
          · rcases argument with ⟨identifier, block, argumentEq, lookup, -, valid, read⟩ |
                ⟨identifier, argumentEq, -, lookup⟩ <;>
              (try simp only at argumentEq) <;> subst argumentEq
            · refine ⟨.lvalue (.local lookup) ?_, rfl, shape⟩
              show Memory.dereferenceLocation _ memory block Offset.zero .full = _
              rw [← (preservation.agrees block valid).dereferenceLocation]
              exact read
            · exact ⟨.temp lookup, rfl, shape⟩
        · obtain ⟨callMemory, callPreservation, steps⟩ :=
            boxRuns temporary member temps memory
          simp only at argumentEq
          subst argumentEq
          subst valueEq
          refine ⟨temps.set temporary (.long Word64.one), callMemory, ?_,
            preservation.trans callPreservation, ?_, .temp ?_, rfl, .inr ⟨_, rfl⟩⟩
          · intro caller continuation
            rw [setupEq]
            exact steps caller continuation
          · intro identifier notMember
            have different : identifier ≠ temporary := fun same => notMember (same ▸ member)
            simp [ClightSemantics.TempEnvironment.set, different]
          · simp [ClightSemantics.TempEnvironment.set]
      obtain ⟨storedVirtual, storeVirtual⟩ :=
        virtual.store_exists_of_validAccess .int64 closureBlock
          (closureArgumentOffset entryIndex) value (by simpa using writable 0 (by simp))
      obtain ⟨stored, store, storedPreservation⟩ :=
        setupPreservation.storeExisting closureValid storeVirtual
      obtain ⟨execution, -⟩ :=
        Closure.exists_papSetterExecution setting
          (.lvalue (.local targetLookup) (by
            show Memory.dereferenceLocation _ setupMemory targetBlock Offset.zero .full = _
            rw [← (setupPreservation.agrees targetBlock targetValid).dereferenceLocation]
            exact targetRead))
          rfl evaluation (by rw [argumentType]; exact Closure.cast_objectPointer_self shape)
          (by simp at fits; omega)
          (closure.of_load_eq (setupPreservation.load closureValid .int32 4).symm
            (setupPreservation.load closureValid .int16Unsigned 18).symm)
          store
      have below :
          ∀ offset (chunk : Clight.MemoryChunk),
            offset + Int.ofNat (Memory.chunkSize chunk) ≤ 24 →
              storedVirtual.load chunk closureBlock offset =
                virtual.load chunk closureBlock offset := by
        intro offset chunk bound
        exact Memory.State.load_store_other_same_block storeVirtual
          (Or.inr (by simp [closureArgumentOffset] at bound ⊢ <;> omega))
      have validStored : ∀ block, virtual.validBlock block → storedVirtual.validBlock block := by
        intro block valid
        unfold Memory.State.validBlock at valid ⊢
        rw [Memory.State.nextBlock_store storeVirtual]
        exact valid
      obtain ⟨finalVirtual, finalTemps, finalMemory, set, finalPreservation, rest⟩ :=
        ih (temps := setupTemps) restIndices (by simp at fits; omega)
          (closure.of_load_eq (below 4 .int32 (by simp [Memory.chunkSize]))
            (below 18 .int16Unsigned (by simp [Memory.chunkSize])))
          (by
            intro position bound
            rw [Memory.State.validAccess_store storeVirtual]
            simpa [Nat.add_assoc, Nat.add_comm 1 position] using
              writable (position + 1) (by simp; omega))
          (by
            rw [← (Memory.State.store_agreesAt_of_ne targetDifferent
              storeVirtual).dereferenceLocation]
            exact targetRead)
          (validStored _ closureValid) (validStored _ targetValid) storedPreservation
          (by simpa using valuesLength)
          (by
            intro entry value member
            rcases arguments entry value
                (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member) with
              ⟨shape, setupEq, argument⟩ | erased
            · refine .inl ⟨shape, setupEq, ?_⟩
              rcases argument with ⟨identifier, block, argumentEq, lookup, different, valid, read⟩ |
                  ⟨identifier, argumentEq, notMember, lookup⟩
              · refine .inl ⟨identifier, block, argumentEq, lookup, different, validStored _ valid,
                  ?_⟩
                rw [← (Memory.State.store_agreesAt_of_ne different
                    storeVirtual).dereferenceLocation]
                exact read
              · exact .inr ⟨identifier, argumentEq, notMember,
                  (setupTempsEq identifier notMember).trans lookup⟩
            · exact .inr erased)
      refine ⟨finalVirtual, finalTemps, finalMemory, ?_, finalPreservation, ?_⟩
      · simp only [closureSetMemory, storeVirtual, Option.bind_some]
        exact set
      · obtain ⟨rest⟩ := rest
        exact ⟨.cons setupSteps execution rest⟩

/--
`exists_papSetterRuns_of_boxSetup` over the entries `surfaceArguments.zipIdx.zip loweredArguments`
of `lowerClosureSetEntries_zipIdx`, whose indices start at `0`, for a list `values` of length
`surfaceArguments.length`, provided `loweredArguments` is at least as long as `surfaceArguments`,
`surfaceArguments.length ≤ numFixed` and the first `surfaceArguments.length` slots of
`closureBlock` are writable in `virtual`.
-/
theorem exists_papSetterRuns_of_boxSetup_zipIdx
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : Closure.PapSetterSetting certified program runtime header function locals)
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {boxStatement : Clight.Ident → Clight.Statement}
    {boxTemps : List Clight.Ident}
    (boxRuns :
      ∀ temporary, temporary ∈ boxTemps →
        ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (memory : Memory.State),
          ∃ callMemory,
            memory.PreservesExistingBlocks callMemory ∧
              ∀ (caller : Clight.Function)
                (continuation : ClightSemantics.Continuation (clightModel program runtime)),
                ∃ traces,
                  ClightSemantics.Steps (clightModel program runtime) functionEntry
                    (.executing caller (Clight.Statement.makeSeq [boxStatement temporary])
                      continuation locals temps memory)
                    traces
                    (.executing caller .skip continuation locals
                      (temps.set temporary (.long Word64.one)) callMemory))
    {setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement}
    {targetIdentifier : Clight.Ident}
    {targetBlock closureBlock : Block}
    {numFixed : Nat}
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    {virtual memory : Memory.State}
    (targetLookup :
      locals targetIdentifier =
        some (targetBlock, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (targetDifferent : targetBlock ≠ closureBlock)
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (fits : surfaceArguments.length ≤ numFixed)
    (closure : Closure.ClosureHeaderRead virtual closureBlock numFixed)
    (writable :
      ∀ position, position < surfaceArguments.length →
        virtual.validAccess .int64 closureBlock (closureArgumentOffset position) .writable = true)
    (targetRead :
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) virtual targetBlock
          Offset.zero .full =
        some (.pointer closureBlock Offset.zero))
    (closureValid : virtual.validBlock closureBlock)
    (targetValid : virtual.validBlock targetBlock)
    (preservation : virtual.PreservesExistingBlocks memory)
    {values : List Value}
    (valuesLength : values.length = surfaceArguments.length)
    (arguments :
      ∀ entry value, (entry, value) ∈ (surfaceArguments.zipIdx.zip loweredArguments).zip values →
        (((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
              ∃ bits, value = .long bits) ∧
            setupOf entry = [] ∧
            ((∃ identifier block,
                entry.2 = .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  locals identifier =
                    some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  block ≠ closureBlock ∧
                  virtual.validBlock block ∧
                  Memory.dereferenceLocation
                      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
                      virtual block Offset.zero .full =
                    some value) ∨
              ∃ identifier,
                entry.2 = .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  identifier ∉ boxTemps ∧
                  temps identifier = some value)) ∨
          ∃ temporary,
            temporary ∈ boxTemps ∧
              setupOf entry = [boxStatement temporary] ∧
              entry.2 = .tempVariable temporary
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              value = .long Word64.one) :
    ∃ finalVirtual finalTemps finalMemory,
      closureSetMemory closureBlock 0 values virtual = some finalVirtual ∧
        finalVirtual.PreservesExistingBlocks finalMemory ∧
        Nonempty
          (PapSetterRuns header
            (.variable targetIdentifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
            setupOf functionEntry locals
            (surfaceArguments.zipIdx.zip loweredArguments) temps memory finalTemps
            finalMemory) := by
  have count : (surfaceArguments.zipIdx.zip loweredArguments).length = surfaceArguments.length := by
    rw [List.length_zip, List.length_zipIdx, Nat.min_eq_left length]
  exact exists_papSetterRuns_of_boxSetup setting boxRuns targetLookup targetDifferent
    (zipIdx_zip_indices length) (by omega) closure
    (by
      intro position bound
      rw [Nat.zero_add]
      exact writable position (by omega))
    targetRead closureValid targetValid preservation (valuesLength.trans count.symm) arguments

/--
`exists_papSetterRuns_of_boxSetup_zipIdx` from the memory `assignedMemory` after the allocator
call `closureAllocationMemory` from `memory` with `numFixed` fixed arguments and the assignment of
the pointer to the fresh block `memory.nextBlock` into the block of the target variable `x`, valid
in `memory`: the virtual memory and the actual memory both start at `assignedMemory`, and the
header reads, writable slots, target read and variable-argument reads come from `memory`.
-/
theorem exists_papSetterRuns_of_boxSetup_of_assign
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : Closure.PapSetterSetting certified program runtime header function locals)
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {boxStatement : Clight.Ident → Clight.Statement}
    {boxTemps : List Clight.Ident}
    (boxRuns :
      ∀ temporary, temporary ∈ boxTemps →
        ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (memory : Memory.State),
          ∃ callMemory,
            memory.PreservesExistingBlocks callMemory ∧
              ∀ (caller : Clight.Function)
                (continuation : ClightSemantics.Continuation (clightModel program runtime)),
                ∃ traces,
                  ClightSemantics.Steps (clightModel program runtime) functionEntry
                    (.executing caller (Clight.Statement.makeSeq [boxStatement temporary])
                      continuation locals temps memory)
                    traces
                    (.executing caller .skip continuation locals
                      (temps.set temporary (.long Word64.one)) callMemory))
    {setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement}
    {targetIdentifier : Clight.Ident}
    {targetBlock : Block}
    {numFixed : Nat}
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    {memory allocatedMemory assignedMemory : Memory.State}
    {code : Value} {arity : Nat}
    (numFixedFit : numFixed < 2 ^ 16)
    (targetLookup :
      locals targetIdentifier =
        some (targetBlock, RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
    (targetValid : memory.validBlock targetBlock)
    (allocated :
      closureAllocationMemory memory code arity numFixed = some allocatedMemory)
    (assigned :
      Memory.assign program.composites
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) allocatedMemory
        targetBlock Offset.zero .full (.pointer memory.nextBlock Offset.zero) assignedMemory)
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (fits : surfaceArguments.length ≤ numFixed)
    {values : List Value}
    (valuesLength : values.length = surfaceArguments.length)
    (arguments :
      ∀ entry value, (entry, value) ∈ (surfaceArguments.zipIdx.zip loweredArguments).zip values →
        (((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
              ∃ bits, value = .long bits) ∧
            setupOf entry = [] ∧
            ((∃ identifier block,
                entry.2 = .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  locals identifier =
                    some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  memory.validBlock block ∧
                  block ≠ targetBlock ∧
                  Memory.dereferenceLocation
                      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                      Offset.zero .full =
                    some value) ∨
              ∃ identifier,
                entry.2 = .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  identifier ∉ boxTemps ∧
                  temps identifier = some value)) ∨
          ∃ temporary,
            temporary ∈ boxTemps ∧
              setupOf entry = [boxStatement temporary] ∧
              entry.2 = .tempVariable temporary
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              value = .long Word64.one) :
    ∃ finalVirtual finalTemps finalMemory,
      closureSetMemory memory.nextBlock 0 values assignedMemory = some finalVirtual ∧
        finalVirtual.PreservesExistingBlocks finalMemory ∧
        Nonempty
          (PapSetterRuns header
            (.variable targetIdentifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
            setupOf functionEntry locals
            (surfaceArguments.zipIdx.zip loweredArguments) temps assignedMemory finalTemps
            finalMemory) := by
  have targetFresh : targetBlock ≠ memory.nextBlock :=
    memory.validBlock_ne_nextBlock targetBlock targetValid
  have agreement : allocatedMemory.AgreesAt assignedMemory memory.nextBlock :=
    Memory.assignLocation_agreesAt_of_ne targetFresh.symm assigned
  have targetRead :
      Memory.dereferenceLocation
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
          assignedMemory targetBlock Offset.zero .full =
        some (.pointer memory.nextBlock Offset.zero) :=
    Memory.assign_readback_of_canonical (chunk := .int64) rfl trivial assigned
  have allocatedPreservation := closureAllocationMemory_preservesExistingBlocks allocated
  have validAssigned :
      ∀ block, allocatedMemory.validBlock block → assignedMemory.validBlock block := by
    intro block valid
    unfold Memory.State.validBlock at valid ⊢
    rw [Memory.nextBlock_assignLocation assigned]
    exact valid
  refine exists_papSetterRuns_of_boxSetup_zipIdx setting boxRuns targetLookup targetFresh length
    fits
    ((Closure.ClosureHeaderRead.of_closureAllocationMemory allocated numFixedFit).of_load_eq
      (agreement.load .int32 4).symm (agreement.load .int16Unsigned 18).symm)
    ?_ targetRead (validAssigned _ (closureAllocationMemory_validBlock allocated))
    (validAssigned _ (allocatedPreservation.validBlock targetValid))
    (Memory.State.PreservesExistingBlocks.refl _) valuesLength ?_
  · intro position bound
    rw [← agreement.validAccess]
    exact closureAllocationMemory_argumentWritable allocated (by omega)
  · intro entry value member
    rcases arguments entry value member with ⟨shape, setupEq, argument⟩ | erased
    · refine .inl ⟨shape, setupEq, ?_⟩
      rcases argument with ⟨identifier, block, argumentEq, lookup, valid, different, read⟩ |
          temporary
      · refine .inl ⟨identifier, block, argumentEq, lookup,
          memory.validBlock_ne_nextBlock block valid,
          validAssigned _ (allocatedPreservation.validBlock valid), ?_⟩
        rw [← (Memory.assignLocation_agreesAt_of_ne different assigned).dereferenceLocation,
          ← allocatedPreservation.dereferenceLocation valid]
        exact read
      · exact .inr temporary
    · exact .inr erased

/--
`exists_papSetterRuns_of_boxSetup_of_assign` from the final memory `finalMemory` of a run
`execution` of the allocation statement whose allocator call is `closureAllocationMemory` and
returns the fresh closure pointer (`Closure.PapAllocationFresh`), on the destination variable `x`.
-/
theorem exists_papSetterRuns_of_boxSetup_of_papAllocationExecution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : Closure.PapSetterSetting certified program runtime header function locals)
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {boxStatement : Clight.Ident → Clight.Statement}
    {boxTemps : List Clight.Ident}
    (boxRuns :
      ∀ temporary, temporary ∈ boxTemps →
        ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (memory : Memory.State),
          ∃ callMemory,
            memory.PreservesExistingBlocks callMemory ∧
              ∀ (caller : Clight.Function)
                (continuation : ClightSemantics.Continuation (clightModel program runtime)),
                ∃ traces,
                  ClightSemantics.Steps (clightModel program runtime) functionEntry
                    (.executing caller (Clight.Statement.makeSeq [boxStatement temporary])
                      continuation locals temps memory)
                    traces
                    (.executing caller .skip continuation locals
                      (temps.set temporary (.long Word64.one)) callMemory))
    {setupOf : (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {arity count : Nat}
    {memory finalMemory : Memory.State}
    {code : Value}
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    {executionTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (execution :
      PapAllocationExecution header destination source arity count locals executionTemps memory
        finalMemory)
    (fresh : Closure.PapAllocationFresh execution code)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (countFit : count < 2 ^ 16)
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (fits : surfaceArguments.length ≤ count)
    {values : List Value}
    (valuesLength : values.length = surfaceArguments.length)
    (arguments :
      ∀ entry value, (entry, value) ∈ (surfaceArguments.zipIdx.zip loweredArguments).zip values →
        (((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
              ∃ bits, value = .long bits) ∧
            setupOf entry = [] ∧
            ((∃ identifier block,
                entry.2 = .variable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  locals identifier =
                    some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  memory.validBlock block ∧
                  block ≠ execution.block ∧
                  Memory.dereferenceLocation
                      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                      Offset.zero .full =
                    some value) ∨
              ∃ identifier,
                entry.2 = .tempVariable identifier
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                  identifier ∉ boxTemps ∧
                  temps identifier = some value)) ∨
          ∃ temporary,
            temporary ∈ boxTemps ∧
              setupOf entry = [boxStatement temporary] ∧
              entry.2 = .tempVariable temporary
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              value = .long Word64.one) :
    ∃ setMemory setTemps setFinalMemory,
      closureSetMemory memory.nextBlock 0 values finalMemory = some setMemory ∧
        setMemory.PreservesExistingBlocks setFinalMemory ∧
        Nonempty
          (PapSetterRuns header
            (.variable destination.generatedLocal.binding.identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
            setupOf
            functionEntry locals (surfaceArguments.zipIdx.zip loweredArguments) temps finalMemory
            setTemps setFinalMemory) := by
  have lookup := execution.localLookup
  rw [destinationType] at lookup
  have cast := execution.castResult
  obtain ⟨allocatedMemory, callMemory⟩ :
      ∃ allocatedMemory : Memory.State, execution.callMemory = allocatedMemory := ⟨_, rfl⟩
  have allocated := fresh.allocated
  rw [callMemory] at allocated
  rw [fresh.result, destinationType, callMemory,
    Closure.cast_objectPointer_self (Or.inl ⟨memory.nextBlock, Offset.zero, rfl⟩)] at cast
  have converted : execution.convertedValue = .pointer memory.nextBlock Offset.zero :=
    (Option.some.inj cast).symm
  have assigned := execution.assignResult
  rw [destinationType, callMemory, converted] at assigned
  exact exists_papSetterRuns_of_boxSetup_of_assign setting boxRuns countFit lookup
    fresh.destinationValid allocated assigned length fits valuesLength arguments

/--
`stateRelation_of_papLetMemoryRun` transported to a memory `actualMemory` that preserves the blocks
of the final memory `finalMemory` of the memory run `run` (the virtual memory of the setter stores
of `exists_papSetterRuns_of_boxSetup`, when box calls of erased arguments run between them): the
generated-function state relation and, from the closure heap relation at `memory`, the closure heap
relation hold at `actualMemory` in a world `laterAllocation` that extends `allocation.extend` with
the same source frontier, which relates the result of the allocation to the pointer
`memory.nextBlock`.
-/
theorem stateRelation_of_papLetMemoryRun_of_preserves
    {ids : ProjectionHeaderClight.Identifiers} {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {code : Name → Value} {sourceState : CertiLean.Runtime.State}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {memory finalMemory actualMemory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation sourceState memory)
    (run : PapLetMemoryRun composites locals code function arity targets memory finalMemory)
    (numFixedFit : fixedArgs.length < arity)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue →
          allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs)
    (fvarId : FVarId)
    (preservation : finalMemory.PreservesExistingBlocks actualMemory) :
    ∃ laterAllocation,
      allocation.extend.Extends laterAllocation ∧
        laterAllocation.sourceNext = allocation.extend.sourceNext ∧
        GeneratedFunctionStateRelation ids composites locals laterAllocation
          ((sourceState.allocateClosure function arity fixedArgs).1.write fvarId
            (sourceState.allocateClosure function arity fixedArgs).2) actualMemory ∧
        (EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory →
          EmbeddedClosureHeapRelation laterAllocation.embedding code
            (sourceState.allocateClosure function arity fixedArgs).1.heap actualMemory) ∧
        laterAllocation.ValueRelation (sourceState.allocateClosure function arity fixedArgs).2
          (.pointer memory.nextBlock Offset.zero) := by
  obtain ⟨stateRelated, closures, resultRelated⟩ :=
    stateRelation_of_papLetMemoryRun relation run numFixedFit lengths related objects fvarId
  obtain ⟨laterAllocation, extension, sourceFrontier, laterRelated⟩ :=
    stateRelated.preserveTarget preservation
  refine ⟨laterAllocation, extension, sourceFrontier, laterRelated, fun heapRelated => ?_,
    resultRelated.transport extension⟩
  exact (closures heapRelated).transport
    (fun _ _ lookup => stateRelated.runtime.heapAddressBelow lookup) extension preservation

/-- The erased value is related to the boxed scalar `lean_box(0)` = `.long 1` in every world. -/
theorem valueRelation_erased_long_one (allocation : BlockAllocation) :
    allocation.ValueRelation CertiLean.Runtime.Value.erased (.long Word64.one) := by
  change EmbeddedValueRelation allocation.embedding (.tagged 0) (.long Word64.one)
  exact ⟨.tagged 0 (Nat.two_pow_pos _), trivial⟩

open Lean.Compiler.LCNF CertiLean.EmitC.ObjectRepresentationReadiness in
/--
`AllocationRemainingFVarReads.papSetterArguments` with erased arguments: the arguments of a partial
application, object variables or erased, emit to Surface-C expressions, and at the position of each
either

* the argument is an object variable, whose emitted local lowers in every lowering state with the
  locals of `loweringState`, without setup or state change, to the variable
  `.variable binding.identifier (lean_object *)` of its binding, whose block holds the target value
  at that position; or
* the argument is erased, its emitted expression is `lean_box(0)` (`Direct.boxCall` of the literal
  `0`) and the target value is `.long 1`, the result of the box call of its setup.

When the source value of every erased argument is the erased value (as `EvalArg.erased` gives), the
target values are related in `allocation` to the source values.
-/
theorem AllocationRemainingFVarReads.papSetterArguments_of_erased
    {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {memory : Memory.State}
    {zeroExpression : Surface.Expr}
    (zeroEmission : Direct.natLiteral directContext 0 = .ok zeroExpression) :
    ∀ {arguments : List (Arg .impure)}, ObjectArgumentsReady directContext arguments →
      ∀ {values : List CertiLean.Runtime.Value},
      (∀ (index : Nat), arguments[index]? = some .erased →
        values[index]? = some CertiLean.Runtime.Value.erased) →
      AllocationRemainingFVarReads program runtime directContext loweringState targetLocals
          targetTemps allocation memory arguments values →
      ∃ (surfaceArguments : List Surface.Expr) (targetValues : List Value),
        arguments.mapM (Direct.emitArg directContext) = .ok surfaceArguments ∧
        targetValues.length = surfaceArguments.length ∧
        (∀ (index : Nat) surfaceArgument targetValue,
          surfaceArguments[index]? = some surfaceArgument →
          targetValues[index]? = some targetValue →
            (∃ argumentId name binding block,
              arguments[index]? = some (.fvar argumentId) ∧
              directContext.local argumentId = .ok (.local name .leanObjectPointer) ∧
              ToClight.findLocal? name loweringState.locals = some binding ∧
              (∀ laterState : ToClight.State, laterState.locals = loweringState.locals →
                (ToClight.lowerExpr LP64ClightContext.context surfaceArgument).run laterState =
                  .ok ({ setup := [],
                         value := .variable binding.identifier
                           (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) },
                    laterState)) ∧
              targetLocals binding.identifier =
                some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              Memory.dereferenceLocation
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                  Offset.zero .full =
                some targetValue) ∨
            (arguments[index]? = some .erased ∧ surfaceArgument = Direct.boxCall zeroExpression ∧
              targetValue = .long Word64.one)) ∧
        ∀ (index : Nat) sourceValue targetValue, values[index]? = some sourceValue →
          targetValues[index]? = some targetValue →
            allocation.ValueRelation sourceValue targetValue := by
  intro arguments ready
  induction ready with
  | nil =>
      intro values _ reads
      cases values with
      | nil => exact ⟨[], [], rfl, rfl, by simp, by simp⟩
      | cons _ _ => exact (reads : Empty).elim
  | @erased arguments tail ih =>
      intro values erasedValues reads
      cases values with
      | nil => exact (reads : Empty).elim
      | cons value values =>
          have valueErased : value = CertiLean.Runtime.Value.erased := by
            simpa using erasedValues 0 rfl
          obtain ⟨surfaceTail, targetTail, emissionTail, targetLength, entriesTail,
              relatedTail⟩ :=
            ih (fun index lookup => by
              simpa only [List.getElem?_cons_succ] using erasedValues (index + 1) lookup) reads.2
          refine ⟨Direct.boxCall zeroExpression :: surfaceTail, .long Word64.one :: targetTail, ?_,
            by simp [targetLength], ?_, ?_⟩
          · rw [List.mapM_cons]
            simp only [Direct.emitArg, Direct.zeroObject, zeroEmission, emissionTail]
            rfl
          · intro index surfaceArgument targetValue surfaceLookup targetLookup
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at surfaceLookup
                simp only [List.getElem?_cons_zero, Option.some.injEq] at targetLookup
                exact .inr ⟨rfl, surfaceLookup.symm, targetLookup.symm⟩
            | succ index =>
                simp only [List.getElem?_cons_succ] at surfaceLookup targetLookup
                simpa only [List.getElem?_cons_succ] using
                  entriesTail index surfaceArgument targetValue surfaceLookup targetLookup
          · intro index sourceValue targetValue sourceLookup targetLookup
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at sourceLookup
                simp only [List.getElem?_cons_zero, Option.some.injEq] at targetLookup
                subst sourceLookup targetLookup valueErased
                exact valueRelation_erased_long_one allocation
            | succ index =>
                simp only [List.getElem?_cons_succ] at sourceLookup targetLookup
                exact relatedTail index sourceValue targetValue sourceLookup targetLookup
  | @fvar argumentId type arguments typeLookup objectType tail ih =>
      intro values erasedValues reads
      cases values with
      | nil => exact (reads : Empty).elim
      | cons value values =>
          let read :
              AllocationCapturedLocalRead program runtime directContext loweringState targetLocals
                targetTemps allocation memory argumentId value := reads.1
          obtain ⟨surfaceTail, targetTail, emissionTail, targetLength, entriesTail,
              relatedTail⟩ :=
            ih (fun index lookup => by
              simpa only [List.getElem?_cons_succ] using erasedValues (index + 1) lookup) reads.2
          have objectSurface : read.sourceSurfaceType = .leanObjectPointer :=
            Direct.Context.local_type_of_isObjectType read.argumentEmission typeLookup
              objectType
          obtain ⟨typeEq, expression, dereference⟩ := read.objectPointerVariable objectSurface
          let readValue : Value := read.targetValue
          refine ⟨.local read.sourceName read.sourceSurfaceType :: surfaceTail,
            readValue :: targetTail, ?_, by simp [targetLength], ?_, ?_⟩
          · rw [List.mapM_cons]
            simp only [Direct.emitArg, read.argumentEmission, emissionTail]
            rfl
          · intro index surfaceArgument targetValue surfaceLookup targetLookup
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at surfaceLookup
                simp only [List.getElem?_cons_zero, Option.some.injEq] at targetLookup
                subst surfaceLookup targetLookup
                refine .inl ⟨argumentId, read.sourceName, read.sourceBinding, read.readBlock, rfl,
                  by rw [← objectSurface]; exact read.argumentEmission,
                  read.sourceBindingLookup, fun laterState localsEqual => ?_,
                  by rw [← typeEq]; exact read.sourceLocalLookup, dereference⟩
                rw [SemanticBridge.lower_local_expression LP64ClightContext.context laterState
                  read.sourceBinding _ _ (by rw [localsEqual]; exact read.sourceBindingLookup),
                  expression]
            | succ index =>
                simp only [List.getElem?_cons_succ] at surfaceLookup targetLookup
                simpa only [List.getElem?_cons_succ] using
                  entriesTail index surfaceArgument targetValue surfaceLookup targetLookup
          · intro index sourceValue targetValue sourceLookup targetLookup
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at sourceLookup
                simp only [List.getElem?_cons_zero, Option.some.injEq] at targetLookup
                subst sourceLookup targetLookup
                exact read.valueRelated
            | succ index =>
                simp only [List.getElem?_cons_succ] at sourceLookup targetLookup
                exact relatedTail index sourceValue targetValue sourceLookup targetLookup

/--
The setup of a setter entry whose lowered argument is a temporary `t`: the box call
`t = lean_box(0);` (the erased entries of `ClosureSetArgumentsLowering.of_erased`); none otherwise.
-/
def erasedBoxSetup {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader) :
    (Surface.Expr × Nat) × Clight.Expr → List Clight.Statement
  | (_, .tempVariable temporary _) =>
      [.call (some temporary) (Clight1.Box.functionExpression boxHeader)
        [emittedNatLiteralClightExpr LP64ClightContext.context 0]]
  | _ => []

/--
The arguments of the setter statements of entries that are erased (`lean_box(0)`) or lower to a
variable in every lowering state with the locals `baseLocals` lower one after another from any
state with those locals, with the setup `erasedBoxSetup`: each erased entry lowers to the fresh
temporary `freshIdentifierSupply.identifier n` of the current state, `n` between the first and the
final `nextFresh`, and each other entry to its variable, with no state change; the final state has
the same locals and the same variables.
-/
theorem _root_.CertiLean.EmitC.Simulation.ClosureSetArgumentsLowering.of_erased
    {directContext : Direct.Context}
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader)
    {zeroExpression : Surface.Expr}
    (zeroEmission : Direct.natLiteral directContext 0 = .ok zeroExpression)
    {baseLocals : List ToClight.LocalBinding}
    {target : Surface.Expr} {targetClight : Clight.Expr}
    (targetLowering :
      ∀ state : ToClight.State, state.locals = baseLocals →
        (ToClight.lowerExpr LP64ClightContext.context target).run state =
          .ok ({ setup := [], value := targetClight }, state)) :
    ∀ (surfaces : List (Surface.Expr × Nat)),
      (∀ entry ∈ surfaces, entry.1 = Direct.boxCall zeroExpression ∨
        ∃ identifier type, ∀ state : ToClight.State, state.locals = baseLocals →
          (ToClight.lowerExpr LP64ClightContext.context entry.1).run state =
            .ok ({ setup := [], value := .variable identifier type }, state)) →
      ∀ (state : ToClight.State), state.locals = baseLocals →
      ∃ (lowered : List ((Surface.Expr × Nat) × Clight.Expr)) (finalState : ToClight.State),
        lowered.map Prod.fst = surfaces ∧
        finalState.locals = baseLocals ∧
        finalState.variables = state.variables ∧
        state.nextFresh ≤ finalState.nextFresh ∧
        ClosureSetArgumentsLowering LP64ClightContext.context target targetClight
          (erasedBoxSetup boxHeader) state lowered finalState ∧
        ∀ entry ∈ lowered,
          (entry.1.1 = Direct.boxCall zeroExpression ∧
            ∃ n, state.nextFresh ≤ n ∧ n < finalState.nextFresh ∧
              entry.2 =
                .tempVariable (LP64ClightContext.freshIdentifierSupply.identifier n)
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) ∨
          ∃ identifier type, entry.2 = .variable identifier type ∧
            ∀ laterState : ToClight.State, laterState.locals = baseLocals →
              (ToClight.lowerExpr LP64ClightContext.context entry.1.1).run laterState =
                .ok ({ setup := [], value := .variable identifier type }, laterState) := by
  intro surfaces
  induction surfaces with
  | nil =>
      intro _ state localsEq
      exact ⟨[], state, rfl, localsEq, rfl, Nat.le_refl _, .nil state, by simp⟩
  | cons entry surfaces ih =>
      intro classify state localsEq
      obtain ⟨surface, index⟩ := entry
      have tailClassify := fun entry member => classify entry (List.mem_cons_of_mem _ member)
      rcases classify (surface, index) List.mem_cons_self with erased | ⟨identifier, type, lowering⟩
      · simp only at erased
        subst erased
        let fresh :=
          LP64ClightContext.freshIdentifierSupply.certificate state
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        obtain ⟨loweredTail, finalState, mapTail, localsFinal, variablesFinal, freshFinal,
            loweringTail, entriesTail⟩ := ih tailClassify fresh.finalState localsEq
        have nextFresh : fresh.finalState.nextFresh = state.nextFresh + 1 := rfl
        refine ⟨((Direct.boxCall zeroExpression, index),
            .tempVariable fresh.identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)) :: loweredTail,
          finalState, by simp [mapTail], localsFinal, variablesFinal, by omega,
          ClosureSetArgumentsLowering.cons_erased compatibility boxHeader zeroEmission
            (targetLowering state localsEq) fresh rfl loweringTail, ?_⟩
        intro entry member
        rcases List.mem_cons.mp member with head | member
        · subst head
          exact .inl ⟨rfl, state.nextFresh, Nat.le_refl _, by omega, rfl⟩
        · rcases entriesTail entry member with
              ⟨erasedEntry, n, low, high, temporary⟩ | variableEntry
          · exact .inl ⟨erasedEntry, n, by omega, high, temporary⟩
          · exact .inr variableEntry
      · obtain ⟨loweredTail, finalState, mapTail, localsFinal, variablesFinal, freshFinal,
            loweringTail, entriesTail⟩ := ih tailClassify state localsEq
        refine ⟨((surface, index), .variable identifier type) :: loweredTail, finalState,
          by simp [mapTail], localsFinal, variablesFinal, freshFinal,
          .cons (targetLowering state localsEq) (lowering state localsEq) loweringTail, ?_⟩
        intro entry member
        rcases List.mem_cons.mp member with head | member
        · subst head
          exact .inr ⟨identifier, type, rfl, lowering⟩
        · exact entriesTail entry member

open Lean.Compiler.LCNF in
/--
The lowering of the setter statements of a pap whose arguments are object variables or erased,
from the reads of `AllocationRemainingFVarReads.papSetterArguments_of_erased`: from any lowering
state `state` with the locals of `loweringState`, the arguments of the entries
`surfaceArguments.zipIdx.zip loweredArguments` lower one after another with the setup
`erasedBoxSetup` (`ClosureSetArgumentsLowering.of_erased`), into a final state with the same
locals and the variables of `state`; at each position, the lowered argument of a variable is the
variable of its binding, whose block holds the target value, and the lowered argument of an erased
argument is the fresh temporary `freshIdentifierSupply.identifier n` of its box call, `n` between
the first and the final `nextFresh`, with the target value `.long 1`.
-/
theorem papSetterLowering_of_erased
    {directContext : Direct.Context}
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader)
    {zeroExpression : Surface.Expr}
    (zeroEmission : Direct.natLiteral directContext 0 = .ok zeroExpression)
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : Memory.State}
    {arguments : List (Arg .impure)} {surfaceArguments : List Surface.Expr}
    {targetValues : List Value}
    (targetLength : targetValues.length = surfaceArguments.length)
    (entries :
      ∀ (index : Nat) surfaceArgument targetValue,
        surfaceArguments[index]? = some surfaceArgument →
        targetValues[index]? = some targetValue →
          (∃ argumentId name binding block,
            arguments[index]? = some (.fvar argumentId) ∧
            directContext.local argumentId = .ok (.local name .leanObjectPointer) ∧
            ToClight.findLocal? name loweringState.locals = some binding ∧
            (∀ laterState : ToClight.State, laterState.locals = loweringState.locals →
              (ToClight.lowerExpr LP64ClightContext.context surfaceArgument).run laterState =
                .ok ({ setup := [],
                       value := .variable binding.identifier
                         (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) },
                  laterState)) ∧
            targetLocals binding.identifier =
              some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            Memory.dereferenceLocation
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                Offset.zero .full =
              some targetValue) ∨
          (arguments[index]? = some .erased ∧ surfaceArgument = Direct.boxCall zeroExpression ∧
            targetValue = .long Word64.one))
    {target : Surface.Expr} {targetClight : Clight.Expr}
    (targetLowering :
      ∀ state : ToClight.State, state.locals = loweringState.locals →
        (ToClight.lowerExpr LP64ClightContext.context target).run state =
          .ok ({ setup := [], value := targetClight }, state))
    {state : ToClight.State} (localsEq : state.locals = loweringState.locals) :
    ∃ (loweredArguments : List Clight.Expr) (finalState : ToClight.State),
      loweredArguments.length = surfaceArguments.length ∧
      finalState.locals = loweringState.locals ∧
      finalState.variables = state.variables ∧
      state.nextFresh ≤ finalState.nextFresh ∧
      ClosureSetArgumentsLowering LP64ClightContext.context target targetClight
        (erasedBoxSetup boxHeader) state (surfaceArguments.zipIdx.zip loweredArguments)
        finalState ∧
      ∀ (index : Nat) (lowered : Clight.Expr) targetValue,
        loweredArguments[index]? = some lowered → targetValues[index]? = some targetValue →
          (∃ argumentId name binding block,
            arguments[index]? = some (.fvar argumentId) ∧
            directContext.local argumentId = .ok (.local name .leanObjectPointer) ∧
            ToClight.findLocal? name loweringState.locals = some binding ∧
            lowered =
              .variable binding.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            targetLocals binding.identifier =
              some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            Memory.dereferenceLocation
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                Offset.zero .full =
              some targetValue) ∨
          (arguments[index]? = some .erased ∧
            ∃ n, state.nextFresh ≤ n ∧ n < finalState.nextFresh ∧
              lowered =
                .tempVariable (LP64ClightContext.freshIdentifierSupply.identifier n)
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              targetValue = .long Word64.one) := by
  have boxLowering_ne :
      ∀ (laterState : ToClight.State) (lowered : Clight.Expr) (afterState : ToClight.State),
        (ToClight.lowerExpr LP64ClightContext.context (Direct.boxCall zeroExpression)).run
            laterState ≠
          .ok ({ setup := [], value := lowered }, afterState) := by
    intro laterState lowered afterState equation
    rw [lowerExpr_boxCall_zero compatibility boxHeader zeroEmission
      (LP64ClightContext.freshIdentifierSupply.certificate laterState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))] at equation
    simp at equation
  have classify :
      ∀ entry ∈ surfaceArguments.zipIdx, entry.1 = Direct.boxCall zeroExpression ∨
        ∃ identifier type, ∀ laterState : ToClight.State,
          laterState.locals = loweringState.locals →
            (ToClight.lowerExpr LP64ClightContext.context entry.1).run laterState =
              .ok ({ setup := [], value := .variable identifier type }, laterState) := by
    intro entry member
    obtain ⟨position, lookup⟩ := List.mem_iff_getElem?.mp member
    rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at lookup
    obtain ⟨surfaceArgument, surfaceLookup, rfl⟩ := lookup
    have bound : position < targetValues.length := by
      rw [targetLength]; exact (List.getElem?_eq_some_iff.mp surfaceLookup).1
    rcases entries position surfaceArgument targetValues[position] surfaceLookup
        (List.getElem?_eq_getElem bound) with
      ⟨_, _, binding, _, _, _, _, lowering, _, _⟩ | ⟨_, surface_eq, _⟩
    · exact .inr ⟨binding.identifier, _, lowering⟩
    · exact .inl surface_eq
  obtain ⟨lowered, finalState, mapFst, localsFinal, variablesFinal, freshFinal, loweringRun,
      loweredEntries⟩ :=
    ClosureSetArgumentsLowering.of_erased compatibility boxHeader zeroEmission targetLowering
      surfaceArguments.zipIdx classify state localsEq
  have zipFstSnd :
      ∀ list : List ((Surface.Expr × Nat) × Clight.Expr),
        (list.map Prod.fst).zip (list.map Prod.snd) = list := by
    intro list
    induction list with
    | nil => rfl
    | cons head tail ih => simp [ih]
  have lowered_eq : surfaceArguments.zipIdx.zip (lowered.map Prod.snd) = lowered := by
    rw [← mapFst]; exact zipFstSnd lowered
  refine ⟨lowered.map Prod.snd, finalState, ?_, localsFinal, variablesFinal, freshFinal,
    by rw [lowered_eq]; exact loweringRun, ?_⟩
  · have lengths := congrArg List.length mapFst
    simpa using lengths
  intro index loweredValue targetValue loweredLookup targetLookup
  rw [List.getElem?_map, Option.map_eq_some_iff] at loweredLookup
  obtain ⟨entry, entryLookup, rfl⟩ := loweredLookup
  have entryFst : (lowered.map Prod.fst)[index]? = some entry.1 := by
    rw [List.getElem?_map, entryLookup]; rfl
  rw [mapFst, List.getElem?_zipIdx, Option.map_eq_some_iff] at entryFst
  obtain ⟨surfaceArgument, surfaceLookup, entry_fst⟩ := entryFst
  have member : entry ∈ lowered := List.mem_of_getElem? entryLookup
  have surface_eq : entry.1.1 = surfaceArgument := by rw [← entry_fst]
  rcases entries index surfaceArgument targetValue surfaceLookup targetLookup with
    ⟨argumentId, name, binding, block, argumentLookup, localEmission, bindingLookup, lowering,
      localLookup, dereference⟩ |
    ⟨argumentErased, surfaceErased, valueOne⟩
  · rcases loweredEntries entry member with
      ⟨erasedEntry, -⟩ | ⟨identifier, type, variable_eq, variableLowering⟩
    · exact (boxLowering_ne state _ state
        (by rw [← erasedEntry, surface_eq]; exact lowering state localsEq)).elim
    · have variableAt := variableLowering state localsEq
      rw [surface_eq] at variableAt
      have same := (lowering state localsEq).symm.trans variableAt
      simp only [Except.ok.injEq, Prod.mk.injEq, ToClight.LoweredExpr.mk.injEq,
        Clight.Expr.variable.injEq, true_and, and_true] at same
      obtain ⟨identifier_eq, type_eq⟩ := same
      refine .inl ⟨argumentId, name, binding, block, argumentLookup, localEmission, bindingLookup,
        ?_, localLookup, dereference⟩
      rw [variable_eq, identifier_eq, type_eq]
  · rcases loweredEntries entry member with
      ⟨-, n, low, high, temporary_eq⟩ | ⟨identifier, type, -, variableLowering⟩
    · exact .inr ⟨argumentErased, n, low, high, temporary_eq, valueOne⟩
    · exact (boxLowering_ne state _ state
        (by rw [← surfaceErased, ← surface_eq]; exact variableLowering state localsEq)).elim

open Lean.Compiler.LCNF in
/--
The entries of the setter statements of a pap with variable and erased arguments meet the
premise of `exists_papSetterRuns_of_boxSetup_of_papAllocationExecution` (with the setup
`erasedBoxSetup boxHeader`, the box statement `t = lean_box(0);` and any list `boxTemps` of
temporaries holding the fresh temporaries `freshIdentifierSupply.identifier n` for
`first ≤ n < final`), from the per-position output of `papSetterLowering_of_erased` and, for each
variable argument, the shape of its target value, the validity of its block and its difference
from the closure block.
-/
theorem papSetterEntries_of_erased
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader)
    {directContext : Direct.Context} {loweringState : ToClight.State}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {memory : Memory.State} {closureBlock : Block}
    {arguments : List (Arg .impure)} {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr} {values : List Value}
    {first final : Nat} {boxTemps : List Clight.Ident}
    (boxTempsCover :
      ∀ n, first ≤ n → n < final →
        LP64ClightContext.freshIdentifierSupply.identifier n ∈ boxTemps)
    (entries :
      ∀ (index : Nat) (lowered : Clight.Expr) targetValue,
        loweredArguments[index]? = some lowered → values[index]? = some targetValue →
          (∃ argumentId name binding block,
            arguments[index]? = some (.fvar argumentId) ∧
            directContext.local argumentId = .ok (.local name .leanObjectPointer) ∧
            ToClight.findLocal? name loweringState.locals = some binding ∧
            lowered =
              .variable binding.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            locals binding.identifier =
              some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            Memory.dereferenceLocation
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                Offset.zero .full =
              some targetValue) ∨
          (arguments[index]? = some .erased ∧
            ∃ n, first ≤ n ∧ n < final ∧
              lowered =
                .tempVariable (LP64ClightContext.freshIdentifierSupply.identifier n)
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              targetValue = .long Word64.one))
    (variableFacts :
      ∀ (index : Nat) argumentId name (binding : ToClight.LocalBinding) block targetValue,
        arguments[index]? = some (.fvar argumentId) →
        directContext.local argumentId = .ok (.local name .leanObjectPointer) →
        ToClight.findLocal? name loweringState.locals = some binding →
        locals binding.identifier =
          some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) →
        values[index]? = some targetValue →
          ((∃ pointerBlock offset, targetValue = .pointer pointerBlock offset) ∨
              ∃ bits, targetValue = .long bits) ∧
            memory.validBlock block ∧ block ≠ closureBlock)
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)} :
    ∀ entry value, (entry, value) ∈ (surfaceArguments.zipIdx.zip loweredArguments).zip values →
      (((∃ pointerBlock offset, value = .pointer pointerBlock offset) ∨
            ∃ bits, value = .long bits) ∧
          erasedBoxSetup boxHeader entry = [] ∧
          ((∃ identifier block,
              entry.2 = .variable identifier
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                locals identifier =
                  some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                memory.validBlock block ∧
                block ≠ closureBlock ∧
                Memory.dereferenceLocation
                    (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                    Offset.zero .full =
                  some value) ∨
            ∃ identifier,
              entry.2 = .tempVariable identifier
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
                identifier ∉ boxTemps ∧
                temps identifier = some value)) ∨
        ∃ temporary,
          temporary ∈ boxTemps ∧
            erasedBoxSetup boxHeader entry =
              [.call (some temporary) (Clight1.Box.functionExpression boxHeader)
                [emittedNatLiteralClightExpr LP64ClightContext.context 0]] ∧
            entry.2 = .tempVariable temporary
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            value = .long Word64.one := by
  intro ⟨⟨surface, index⟩, lowered⟩ value member
  obtain ⟨position, lookup⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some] at lookup
  obtain ⟨⟨_, loweredLookup⟩, valueLookup⟩ := lookup
  rcases entries position lowered value loweredLookup valueLookup with
    ⟨argumentId, name, binding, block, argumentLookup, localEmission, bindingLookup, lowered_eq,
      localLookup, dereference⟩ |
    ⟨_, n, low, high, temporary_eq, valueOne⟩
  · obtain ⟨pointerOrLong, valid, different⟩ :=
      variableFacts position argumentId name binding block value argumentLookup localEmission
        bindingLookup localLookup valueLookup
    subst lowered_eq
    exact .inl ⟨pointerOrLong, rfl,
      .inl ⟨binding.identifier, block, rfl, localLookup, valid, different, dereference⟩⟩
  · subst temporary_eq
    exact .inr ⟨_, boxTempsCover n low high, rfl, rfl, valueOne⟩

/--
`exists_papSetterRuns_of_boxSetup_of_papAllocationExecution` for a pap with variable and erased
arguments, at the function entry `Clight1FunctionEntry program runtime` (where `lean_box` runs):
the box setups run by `clight1BoxSetupRuns` from the resolved `lean_box` target `boxTarget`, and
the entries meet its premise by `papSetterEntries_of_erased`, with the fresh temporaries `first ≤ n
< final` as box temporaries.
-/
theorem exists_papSetterRuns_of_erased_of_papAllocationExecution
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {boundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output
        resolved boundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {header :
      PartialApplicationHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {function : Clight.Function}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (setting : Closure.PapSetterSetting certified program runtime header function locals)
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {functionName : Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context
        functionName info}
    {arity count : Nat}
    {memory finalMemory : Memory.State}
    {code : Value}
    {surfaceArguments : List Surface.Expr}
    {loweredArguments : List Clight.Expr}
    {executionTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (execution :
      PapAllocationExecution header destination source arity count locals executionTemps memory
        finalMemory)
    (fresh : Closure.PapAllocationFresh execution code)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
    (countFit : count < 2 ^ 16)
    (length : surfaceArguments.length ≤ loweredArguments.length)
    (fits : surfaceArguments.length ≤ count)
    {values : List Value}
    (valuesLength : values.length = surfaceArguments.length)
    {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader)
    (boxTarget :
      ∀ (temps : ClightSemantics.TempEnvironment (clightModel program runtime))
        (memory : Memory.State),
        Clight1.BoxCallExecution.ResolvedTarget (clightModel program runtime) locals temps
          memory LP64ClightContext.context boxHeader)
    {arguments : List (Lean.Compiler.LCNF.Arg .impure)} {first final : Nat}
    (entries :
      ∀ (index : Nat) (lowered : Clight.Expr) targetValue,
        loweredArguments[index]? = some lowered → values[index]? = some targetValue →
          (∃ argumentId name binding block,
            arguments[index]? = some (.fvar argumentId) ∧
            directContext.local argumentId = .ok (.local name .leanObjectPointer) ∧
            ToClight.findLocal? name loweringState.locals = some binding ∧
            lowered =
              .variable binding.identifier
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            locals binding.identifier =
              some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
            Memory.dereferenceLocation
                (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) memory block
                Offset.zero .full =
              some targetValue) ∨
          (arguments[index]? = some .erased ∧
            ∃ n, first ≤ n ∧ n < final ∧
              lowered =
                .tempVariable (LP64ClightContext.freshIdentifierSupply.identifier n)
                  (RuntimeHeaderClight.objectPointerType LP64ClightContext.context) ∧
              targetValue = .long Word64.one))
    (variableFacts :
      ∀ (index : Nat) argumentId name (binding : ToClight.LocalBinding) block targetValue,
        arguments[index]? = some (.fvar argumentId) →
        directContext.local argumentId = .ok (.local name .leanObjectPointer) →
        ToClight.findLocal? name loweringState.locals = some binding →
        locals binding.identifier =
          some (block, RuntimeHeaderClight.objectPointerType LP64ClightContext.context) →
        values[index]? = some targetValue →
          ((∃ pointerBlock offset, targetValue = .pointer pointerBlock offset) ∨
              ∃ bits, targetValue = .long bits) ∧
            memory.validBlock block ∧ block ≠ execution.block) :
    ∃ setMemory setTemps setFinalMemory,
      closureSetMemory memory.nextBlock 0 values finalMemory = some setMemory ∧
        setMemory.PreservesExistingBlocks setFinalMemory ∧
        Nonempty
          (PapSetterRuns header
            (.variable destination.generatedLocal.binding.identifier
              (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
            (erasedBoxSetup boxHeader)
            (Clight1FunctionEntry program runtime) locals
            (surfaceArguments.zipIdx.zip loweredArguments)
            temps finalMemory setTemps setFinalMemory) :=
  exists_papSetterRuns_of_boxSetup_of_papAllocationExecution setting
    (boxTemps :=
      (List.range' first (final - first)).map LP64ClightContext.freshIdentifierSupply.identifier)
    (fun temporary _ => clight1BoxSetupRuns program runtime boxHeader boxTarget temporary)
    execution fresh destinationType countFit length fits valuesLength
    (papSetterEntries_of_erased boxHeader
      (fun n low high => List.mem_map.mpr ⟨n, List.mem_range'_1.mpr ⟨low, by omega⟩, rfl⟩)
      entries variableFacts)

open Lean.Compiler.LCNF in
/--
The value at the position of an erased argument of an evaluated argument list is the erased value
of the runtime model: the premise `erasedValues` of `papSetterArguments_of_erased`.
-/
theorem _root_.CertiLean.EvalArgs.getElem?_erased {rt : RuntimeModel} {state : rt.State}
    {arguments : List (Arg .impure)} {values : List rt.Value}
    (evaluation : EvalArgs rt state arguments values) :
    ∀ (index : Nat), arguments[index]? = some .erased → values[index]? = some rt.erased := by
  induction evaluation with
  | nil => intro index lookup; simp at lookup
  | cons head _ ih =>
      intro index lookup
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
          subst lookup
          simp [head.erased_value]
      | succ index =>
          simp only [List.getElem?_cons_succ] at lookup ⊢
          exact ih index lookup

open Lean.Compiler.LCNF in
/--
The setter target `x` of a partial-application let lowers as in `LetLocal.lowerPapSetterTarget`
in every lowering state with the locals of the let, not only after its fresh temporary: the premise
`targetLowering` of `papSetterLowering_of_erased`.
-/
theorem _root_.CertiLean.EmitC.Simulation.LetLocal.lowerPapSetterTarget_of_locals
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    (destination :
      LetLocal directContext clightContext loweringState declaration)
    (destinationType :
      destination.generatedLocal.binding.type =
        RuntimeHeaderClight.objectPointerType clightContext)
    (state : ToClight.State) (localsEq : state.locals = loweringState.locals) :
    (ToClight.lowerExpr clightContext
        (.local (Direct.binderName declaration.binderName)
          destination.destinationSurfaceType)).run state =
      .ok
        ({ setup := []
           value :=
             .variable destination.generatedLocal.binding.identifier
               (RuntimeHeaderClight.objectPointerType clightContext) },
          state) := by
  have resolves :
      ToClight.findLocal? (Direct.binderName declaration.binderName) state.locals =
        some destination.generatedLocal.binding := by
    rw [localsEq]
    exact destination.generatedLocal.resolves
  rw [SemanticBridge.lower_local_expression clightContext state
    destination.generatedLocal.binding _ _ resolves]
  simp [ToClight.localExpr, destination.generatedLocal.kind, destinationType,
    ToClight.decayArray, Clight.Expr.typeOf, RuntimeHeaderClight.objectPointerType,
    GeneratedMain.objectPointerType, ToClight.pointerType]

open Lean.Compiler.LCNF in
/--
The setter statements of a `PapLetLowering` lower from a lowering state `state` to the setter
calls over the entries of a `ClosureSetArgumentsLowering` with the setup `erasedBoxSetup boxHeader`
from `state` to `finalState` (the one of `papSetterLowering_of_erased`), each call after the setup
of its entry: `PapLetLowering.setterLowering` with erased arguments.
-/
theorem _root_.CertiLean.EmitC.Simulation.PapLetLowering.setterLowering_of_erased
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {header :
      EmitC.PartialApplicationHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState declaration}
    {functionName : Lean.Name}
    {info : Direct.FunctionInfo}
    {source :
      PartialApplicationSourceFunction directContext LP64ClightContext.context functionName info}
    {arguments : Array (Arg .impure)}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)}
    (lowering : PapLetLowering header destination source arguments fresh)
    {boxRuntimeHeader : Program.HeaderBoundary}
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context boxRuntimeHeader)
    {loweredArguments : List Clight.Expr}
    (length : lowering.surfaceArguments.length ≤ loweredArguments.length)
    {state finalState : ToClight.State}
    (argumentsLowering :
      ClosureSetArgumentsLowering LP64ClightContext.context
        (.local (Direct.binderName declaration.binderName) destination.destinationSurfaceType)
        (.variable destination.generatedLocal.binding.identifier
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context))
        (erasedBoxSetup boxHeader) state (lowering.surfaceArguments.zipIdx.zip loweredArguments)
        finalState) :
    (ToClight.lowerStatements LP64ClightContext.context lowering.setterStatements).run state =
      .ok
        ((lowering.surfaceArguments.zipIdx.zip loweredArguments).map fun entry =>
            Clight.Statement.makeSeq
              (erasedBoxSetup boxHeader entry ++
                [.call none
                  (.variable header.setterIdentifier
                    (EmitC.PartialApplicationHeaderClight.setterFunctionType
                      LP64ClightContext.context))
                  [.variable destination.generatedLocal.binding.identifier
                      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
                    emittedNatLiteralClightExpr LP64ClightContext.context entry.1.2,
                    entry.2]]),
          finalState) :=
  lowerClosureSetEntries compatibility header argumentsLowering
    (by rw [List.map_fst_zip (by simpa using length)]; exact lowering.setterEmission)

end CertiLean.CompCert.V318.Concrete.Runtime
