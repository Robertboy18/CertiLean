/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.RunReset
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Source.Ownership.ReuseBody

/-!
# The counted run of the stores of a reused cell

The fast arm of Lean's reuse switch on the token `t` of a `resetjp` join point stores the fields of
the new value into the cell of `t` and jumps with `jmp r t`: the code
`(oset t[i] := v)*; jmp r t` that `Source.Ownership.storedFields` reads.

* `LocatedEntryRelation.countedStoredFieldsRecursive`: every such code has a counted simulation at
  the fact of its code, under lexical entries anchored at `root`, from `headroom`, when every store
  reaches the fact of the code after it, the fact of every store makes the object of `t` counted,
  and every jump `jmp r t` has one. The steps: each store of a
  local by `countedObjectSetRecursive`, each store of the erased value by
  `countedErasedObjectSetRecursive`, along the code (`storedFields_succ_eq_some`), at every
  premise `extra` that the stores carry over (`countedStoredFieldsRecursiveWith`).
* `LocatedEntryRelation.countedReuseFastArmRecursive`: the fast arm of a reuse switch
  (`Source.Ownership.reuseSwitchOf?_eq_some`), the stores after an optional `setTag t`, by
  `countedSetTagRecursive` and `countedStoredFieldsRecursive`, at every premise `extra` that the
  `setTag` and the stores carry over (`countedReuseFastArmRecursiveWith`).
* `LocatedEntryRelation.countedReuseSwitchRecursive`: the reuse switch `cases f` itself at every
  fact that makes the object of `t` counted, its arms at that fact (`State.CountedAt`): the `if`
  on the byte `f` (`countedScalarIfRecursive`), the
  fast arm, and the slow arm, the allocation `let a := ctor info args` followed by its scalar
  stores (`countedReferenceConstructorLetStripRecursive`), which end in the jump when their slots
  fit (`ScalarSlotFits`, `ScalarSetChain.strip_eq_jmp_of_storedScalars`).
* `LocatedEntryRelation.countedReuseJoinRecursive`: the join declaration `jp r z := body` followed
  by such a switch whose arms jump to `r`: the `jp` step and the two jumps into `body`
  (`JumpStructuralEnvironment.countedJumpRecursive`), when `body` has a counted simulation at the
  fact that the bindings of the parameters of `r` give.
* `LocatedEntryRelation.countedReuseSwitchTailRecursive` and
  `LocatedEntryRelation.countedReuseJoinTailRecursive`: the same blocks followed by every Clight
  tail, the form in which the body of a `resetjp` join point declares `reusejp` before its lowered
  join points (`countedScalarIfTailRecursive`, `LocatedRecursiveWith.joinPoint`), and their forms
  at every premise `extra` that the steps of the arms and the jumps carry over
  (`countedReuseSwitchTailRecursiveWith`, `countedReuseJoinTailRecursiveWith`).
  Both hold at every fact along the arms that the selection of the arm gives, the stores of the
  fast arm keep and that makes the object of `t` counted at the `setTag` and the stores of the fast
  arm, the allocation of the slow arm gives and its scalar stores keep
  (`countedReferenceConstructorLetStripRecursiveWith`); the join point's jumps bind its parameters
  from the fact at each jump. `countedReuseSwitchRecursive` and `countedReuseJoinRecursive` use
  them at the arm facts `State.CountedAt t`, which the `setTag` and the stores keep
  (`SetTag.keepsCounted`, `ObjectSet.keepsCounted`).
* `LocatedEntryRelation.countedResetReuseJoinRecursive`: a `resetjp` join point whose body is such a
  reuse join point: `countedResetJoinRecursive`, whose body premise is
  `countedReuseJoinTailRecursive` at the lowered join points of the body, at every pair of arm
  facts.

It holds for every program, every code that `storedFields` reads, every fact along it and every
jump at its end.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Simulation
open Lean.Compiler.LCNF

/-- `ScalarSlotFits slot`: the slot of a scalar store that `Source.Ownership.storedScalars` reads
has the conditions of `ScalarSetChain`. The index of a `USize` field fits in 32 bits; the byte
offset `8 * i + k` of a scalar of type `type` fits in 32 bits and its byte position
`8 + 8 * i + k` in the object block is a multiple of the alignment of the store of its type. A
store whose type is not a constant has no slot (`none`) and does not fit. -/
def ScalarSlotFits : Option Source.Ownership.Slot → Prop
  | some (.usize index) => index < UInt32.size
  | some (.scalar wordIndex offset typeName) =>
      8 * wordIndex + offset < UInt32.size ∧
        Int.ofNat (8 + 8 * wordIndex + offset) %
            ScalarSetRuntimeLayer.storeAlignment (.const typeName []) = 0
  | none => False

/-- The scalar stores into `a` that `Source.Ownership.storedScalars a fuel` reads off `code`, when
every slot fits (`ScalarSlotFits`), are the run of setters that `ScalarSetChain.strip a` removes:
what it keeps is the jump `jmp r a` at their end. -/
theorem ScalarSetChain.strip_eq_jmp_of_storedScalars {a r : Lean.FVarId} {fuel : Nat}
    {code : Code .impure} {ys : List (Option Source.Ownership.Slot × Lean.FVarId)}
    (parsed : Source.Ownership.storedScalars a fuel code = some (ys, r))
    (fits : ∀ y ∈ ys, ScalarSlotFits y.1) :
    ∃ args : Array (Arg .impure), args.toList = [.fvar a] ∧
      ScalarSetChain.strip a code = .jmp r args := by
  induction fuel generalizing code ys with
  | zero => simp [Source.Ownership.storedScalars] at parsed
  | succ fuel ih =>
      rcases Source.Ownership.storedScalars_succ_eq_some parsed with
        ⟨i, offset, y, type, next, ys', rfl, rest, rfl⟩ | ⟨i, y, next, ys', rfl, rest, rfl⟩ |
          ⟨args, rfl, argsEq, rfl⟩
      · have slot := fits _ (List.mem_cons.mpr (Or.inl rfl))
        have tail := ih rest fun y mem => fits y (List.mem_cons.mpr (Or.inr mem))
        cases type
        case const typeName levels =>
          cases levels
          case nil =>
            obtain ⟨fit, aligned⟩ := slot
            have conditions :
                a.name = a.name ∧ 8 * i + offset < UInt32.size ∧
                  Int.ofNat (8 + 8 * i + offset) %
                      ScalarSetRuntimeLayer.storeAlignment (.const typeName []) = 0 :=
              ⟨rfl, fit, aligned⟩
            rw [ScalarSetChain.strip, ite_eq_left_of_eq_true _ _ (eq_true conditions)]
            exact tail
          all_goals exact (slot : False).elim
        all_goals exact (slot : False).elim
      · have tail := ih rest fun y mem => fits y (List.mem_cons.mpr (Or.inr mem))
        have conditions : a.name = a.name ∧ i < UInt32.size :=
          ⟨rfl, fits _ (List.mem_cons.mpr (Or.inl rfl))⟩
        rw [ScalarSetChain.strip, ite_eq_left_of_eq_true _ _ (eq_true conditions)]
        exact tail
      · exact ⟨args, argsEq, rfl⟩

/-- The code `(oset t[i] := v)*; jmp r t` that `Source.Ownership.storedFields t fuel` reads emits
no join point. -/
theorem emitJoinPoints_of_storedFields {directContext : Direct.Context} {t r : Lean.FVarId}
    {fuel : Nat} {code : Code .impure} {stores : List (Nat × Arg .impure)}
    (parsed : Source.Ownership.storedFields t fuel code = some (stores, r)) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  induction fuel generalizing code stores with
  | zero => simp [Source.Ownership.storedFields] at parsed
  | succ fuel ih =>
      rcases Source.Ownership.storedFields_succ_eq_some parsed with
        ⟨_, _, _, _, rfl, rest, rfl⟩ | ⟨_, rfl, _, rfl⟩
      · simpa only [Direct.emitJoinPoints] using ih rest
      · simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

/-- The code `(sset a[i, k] : type := y | uset a[i] := y)*; jmp r a` that
`Source.Ownership.storedScalars a fuel` reads emits no join point. -/
theorem emitJoinPoints_of_storedScalars {directContext : Direct.Context} {a r : Lean.FVarId}
    {fuel : Nat} {code : Code .impure} {ys : List (Option Source.Ownership.Slot × Lean.FVarId)}
    (parsed : Source.Ownership.storedScalars a fuel code = some (ys, r)) :
    Direct.emitJoinPoints directContext code = .ok [] := by
  induction fuel generalizing code ys with
  | zero => simp [Source.Ownership.storedScalars] at parsed
  | succ fuel ih =>
      rcases Source.Ownership.storedScalars_succ_eq_some parsed with
        ⟨_, _, _, _, _, _, rfl, rest, rfl⟩ | ⟨_, _, _, _, rfl, rest, rfl⟩ | ⟨_, rfl, _, rfl⟩
      · simpa only [Direct.emitJoinPoints] using ih rest
      · simpa only [Direct.emitJoinPoints] using ih rest
      · simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

namespace LocatedEntryRelation

open Lean
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/--
**The stores of the fast reuse arm, with a carried premise.** Every code `(oset t[i] := v)*;
jmp r t` that `storedFields t fuel` reads has a simulation from `headroom` at the fact `fact code`
of its code `code` and the premise `extra`, under lexical entries anchored at `root`, under any
runtime that includes the constructor layer (`includes`), at the premises of
`countedStoredFieldsRecursive`, when every jump `jmp r t` has one at its fact and `extra`
(`jump`), `extra` keeps the target memory a preserving step keeps (`extraPreserve`) and every call
of the external `lean_ctor_set` on the block of a heap object, from a state relation of the locals,
with a final memory that keeps every other block and assigns the stored value to the field's slot,
carries `extra` over the source `ObjectSet` of the object (`extraObjectSet`). `environment`
identifies the checked program, the function's compiler context and its emitted names.
-/
theorem countedStoredFieldsRecursiveWith
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t r : FVarId} {root : Option LexicalRoot}
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        fact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → fact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        fact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → fact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        fact (.oset t index value next) source → source.CountedAt t)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation
          executionContinuation targetLocals rootAllocation sourceJoins sourceResult
          resultRelation (.jmp r args) [] root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ => fact (.jmp r args) sourceState,
              extra]))
    {fuel : Nat} {code : Code .impure} {stores : List (Nat × Arg .impure)}
    (parsed : Source.Ownership.storedFields t fuel code = some (stores, r)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact code sourceState, extra]) := by
  induction fuel generalizing code stores with
  | zero => simp [Source.Ownership.storedFields] at parsed
  | succ fuel nextRecursive =>
    rcases Source.Ownership.storedFields_succ_eq_some parsed with
      ⟨index, value, next, _, rfl, nextParsed, _⟩ | ⟨args, rfl, argsShape, _⟩
    · cases value with
      | fvar valueId =>
        exact countedObjectSetRecursive includes environment header stored storedCounted
          (extraObjectSet (index := index)) (nextRecursive nextParsed)
      | erased =>
        exact countedErasedObjectSetRecursive includes environment header storedErased
          storedCounted extraPreserve (extraObjectSet (index := index)) (nextRecursive nextParsed)
      | type _ impure => cases impure
    · exact jump argsShape

/--
**The stores of the fast reuse arm.** Every code `(oset t[i] := v)*; jmp r t` that
`storedFields t fuel` reads has a counted simulation from `headroom` at the fact `fact code` of its
code `code`, under lexical entries anchored at `root`, under any runtime that includes the
constructor layer (`includes`), when every source `ObjectSet` of a store of a local (`stored`) or of
the erased value (`storedErased`) from the fact of the store reaches the fact of the code after it,
the fact of every store makes the object of `t` counted (`storedCounted`, `State.CountedAt`), so the
setter writes a writable object, and every jump `jmp r t` has a simulation from `headroom` at its
fact (`jump`). `environment`
identifies the checked program, the function's compiler context and its emitted names.
It is `countedStoredFieldsRecursiveWith` at the premise `True`.
-/
theorem countedStoredFieldsRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t r : FVarId} {root : Option LexicalRoot}
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        fact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → fact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        fact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → fact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        fact (.oset t index value next) source → source.CountedAt t)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation
          reserved rootMemory sourceJoins sourceResult resultRelation headroom
          (fact (.jmp r args)) (.jmp r args) root)
    {fuel : Nat} {code : Code .impure} {stores : List (Nat × Arg .impure)}
    (parsed : Source.Ownership.storedFields t fuel code = some (stores, r)) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom (fact code) code
      root :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedStoredFieldsRecursiveWith includes environment header stored storedErased
      storedCounted (extra := fun _ _ _ => True) (by unfold KeepsPreserveTarget; intros; trivial)
      (by intros; trivial) (fun argsShape => LocatedRecursiveWith.withTrue_iff.mpr (jump argsShape))
      parsed)

/--
**The fast reuse arm, with a carried premise.** The fast arm `fast` of a reuse switch on the token
`t` (`sw`) has a simulation from `headroom` at the fact `fact fast` and the premise `extra`, under
lexical entries anchored at `root`, at the premises of `countedReuseFastArmRecursive`, when the
premises of `countedStoredFieldsRecursiveWith` hold at the target `sw.target` and every call of the
external `lean_ctor_set_tag` on the block of a heap object, from a state relation of the locals,
with a final memory that keeps every other block and assigns the tag to the header's tag bits,
carries `extra` over the source `SetTag` of the object (`extraSetTag`).
-/
theorem countedReuseFastArmRecursiveWith
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : Runtime.State} {value : Runtime.Value},
        fact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → fact code later)
    (taggedCounted :
      ∀ {tag : Nat} {code : Code .impure} {source : Runtime.State},
        fact (.setTag t tag code) source → source.CountedAt t)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        fact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → fact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        fact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → fact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        fact (.oset t index value next) source → source.CountedAt t)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraSetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation
          executionContinuation targetLocals rootAllocation sourceJoins sourceResult
          resultRelation (.jmp sw.target args) [] root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ => fact (.jmp sw.target args) sourceState,
              extra]))
    {fuel : Nat} {fast : Code .impure}
    (shape :
      (∃ tag code, fast = .setTag t tag code ∧ sw.tag? = some tag ∧
          Source.Ownership.storedFields t fuel code = some (sw.stores, sw.target)) ∨
        (sw.tag? = none ∧
          Source.Ownership.storedFields t fuel fast = some (sw.stores, sw.target))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation fast [] root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact fast sourceState, extra]) := by
  rcases shape with ⟨tag, code, rfl, _, parsed⟩ | ⟨_, parsed⟩
  · exact countedSetTagRecursive setterIncludes environment tagHeader tagged taggedCounted
      (extraSetTag (tag := tag))
      (countedStoredFieldsRecursiveWith includes environment header stored storedErased
        storedCounted extraPreserve @extraObjectSet jump parsed)
  · exact countedStoredFieldsRecursiveWith includes environment header stored storedErased
      storedCounted extraPreserve @extraObjectSet jump parsed

/--
**The fast reuse arm.** The fast arm `fast` of a reuse switch on the token `t` (`sw`, in the shape
of `Source.Ownership.reuseSwitchOf?_eq_some`: `setTag t tag` before the stores when `sw.tag?` is
`some tag`, the stores alone otherwise) has a counted simulation from `headroom` at the fact
`fact fast`, under lexical entries anchored at `root`, when the premises of
`countedStoredFieldsRecursive` hold at the target `sw.target` and every source `SetTag` of the value
of `t` from the fact of `setTag t tag code` reaches the fact of `code` (`tagged`) and that fact
makes the object of `t` counted (`taggedCounted`), under a runtime that includes the scalar-setter
layer (`setterIncludes`). It is `countedReuseFastArmRecursiveWith` at the premise `True`.
-/
theorem countedReuseFastArmRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : Runtime.State} {value : Runtime.Value},
        fact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → fact code later)
    (taggedCounted :
      ∀ {tag : Nat} {code : Code .impure} {source : Runtime.State},
        fact (.setTag t tag code) source → source.CountedAt t)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        fact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → fact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        fact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → fact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        fact (.oset t index value next) source → source.CountedAt t)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation
          reserved rootMemory sourceJoins sourceResult resultRelation headroom
          (fact (.jmp sw.target args)) (.jmp sw.target args) root)
    {fuel : Nat} {fast : Code .impure}
    (shape :
      (∃ tag code, fast = .setTag t tag code ∧ sw.tag? = some tag ∧
          Source.Ownership.storedFields t fuel code = some (sw.stores, sw.target)) ∨
        (sw.tag? = none ∧
          Source.Ownership.storedFields t fuel fast = some (sw.stores, sw.target))) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom (fact fast) fast
      root :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedReuseFastArmRecursiveWith includes setterIncludes environment header tagHeader tagged
      taggedCounted stored storedErased storedCounted (extra := fun _ _ _ => True)
      (by unfold KeepsPreserveTarget; intros; trivial) (by intros; trivial) (by intros; trivial)
      (fun argsShape => LocatedRecursiveWith.withTrue_iff.mpr (jump argsShape)) shape)

/--
**The reuse switch, followed by a Clight tail, with a carried premise.** A `cases f` block whose
alternatives `reuseSwitchOf? fuel t` reads (`sw`), followed by `clightTail`, has a simulation at the
entry premises `CountsReady headroom`, `fact` and `extra`, at the premises of
`countedReuseSwitchTailRecursive`, when the jumps of both arms have simulations at their facts and
`extra` (`jump`, `slowJump`) and `extra` survives every step of the arms: target-only activity
(`extraPreserve`), the `setTag` and the stores of the fast arm (`extraSetTag`, `extraObjectSet`),
the allocation of the slow arm, given the scalar heap relation that it keeps when the constructor
has no `size_t` field and fewer than eight scalar bytes (`extraConstructor`), and the scalar
stores of the slow arm (`extraStore`). The `if` is `countedScalarIfTailRecursiveWith`, the fast arm
`countedReuseFastArmRecursiveWith` and the slow arm
`countedReferenceConstructorLetStripRecursiveStore`.
-/
theorem countedReuseSwitchTailRecursiveWith
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t flag : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom fuel : Nat} {fact : Runtime.State → Prop} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {clightTail : List Clight.Statement}
    {armFact : Code .impure → Runtime.State → Prop} {allocatedFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (armsFact :
      ∀ {source : Runtime.State} {byte : UInt8} {code : Code .impure}, fact source →
        source.read flag = some (.scalar (.uint8 byte)) →
          selectAlt? byte.toNat alternatives = some code → armFact code source)
    (tagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : Runtime.State} {value : Runtime.Value},
        armFact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → armFact code later)
    (taggedCounted :
      ∀ {tag : Nat} {code : Code .impure} {source : Runtime.State},
        armFact (.setTag t tag code) source → source.CountedAt t)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        armFact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → armFact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        armFact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → armFact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        armFact (.oset t index value next) source → source.CountedAt t)
    (allocated :
      ∀ {next : Code .impure} {state evaluatedState : Runtime.State} {value : Runtime.Value},
        armFact (.let sw.alloc next) state →
          EvalLet (Runtime.model primitives) state sw.alloc.type sw.alloc.value evaluatedState
              value →
            allocatedFact ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value))
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        allocatedFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            allocatedFact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        allocatedFact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            allocatedFact later)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraSetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (extraConstructor :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
        sourceState.allocateConstructor sw.info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          (sw.info.usize = 0 → sw.info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value)
              laterMemory)
    (extraStore : KeepsScalarStoreExtend extra)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation
          (.jmp sw.target args) [] root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ => armFact (.jmp sw.target args) sourceState,
              extra]))
    (slowJump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.alloc.fvarId] →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation
          (.jmp sw.target args) [] root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ => allocatedFact sourceState, extra]))
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.cases (.mk typeName resultType flag ⟨alternatives⟩)) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  obtain ⟨fastInfo, slowInfo, fast, next, args, rfl, _, _, fastShape, valueShape, _,
      scalarsShape⟩ := Source.Ownership.reuseSwitchOf?_eq_some switch
  have joins :
      ∀ alt ∈ [Alt.ctorAlt fastInfo fast, .ctorAlt slowInfo (.let sw.alloc next)],
        Direct.emitJoinPoints directContext alt.getCode = .ok [] := by
    intro alt mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases fastShape with ⟨_, _, rfl, _, parsed⟩ | ⟨_, parsed⟩
      · simpa only [Alt.getCode, Direct.emitJoinPoints] using
          emitJoinPoints_of_storedFields parsed
      · exact emitJoinPoints_of_storedFields parsed
    · obtain rfl := List.mem_singleton.mp mem
      simpa only [Alt.getCode, Direct.emitJoinPoints] using
        emitJoinPoints_of_storedScalars scalarsShape
  refine countedScalarIfTailRecursiveWith (armFact := fun alt => armFact alt.getCode)
    compatibility
    flagType rfl joins (fun alt mem => ?_)
    (fun _ _ _ _ holds read selection => armsFact holds read selection)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact countedReuseFastArmRecursiveWith (fact := armFact) includes setterIncludes environment
      header tagHeader tagged taggedCounted stored storedErased storedCounted extraPreserve
      @extraSetTag @extraObjectSet jump fastShape
  · obtain rfl := List.mem_singleton.mp mem
    obtain ⟨slowArgs, slowArgsEq, stripped⟩ :=
      ScalarSetChain.strip_eq_jmp_of_storedScalars scalarsShape fits
    refine countedReferenceConstructorLetStripRecursiveStore includes setterIncludes environment
      header setters littleEndian valueShape reference room
      (fun holds _ evaluation => allocated holds evaluation) extraConstructor extraStore
      scalarFact usizeFact ?_
    rw [stripped]
    exact slowJump slowArgsEq

/--
**The reuse switch, followed by a Clight tail.** A `cases f` block whose
alternatives `reuseSwitchOf? fuel t` reads (`sw`), followed by `clightTail`, has a simulation at
the root frame of `reserved` and `rootMemory`, no invariant, the tail `clightTail`, the root
`root` and the entry premises `CountsReady headroom` and `fact`, for every fact `armFact code` along
the arms and every fact `allocatedFact` after the allocation of the slow arm: when the selection of
an arm by the byte of `f` from `fact` gives the fact of its code (`armsFact`); along the fast arm,
the `setTag` and the stores keep it (`tagged`, `stored`, `storedErased`) and make the object of
`t` counted (`taggedCounted`, `storedCounted`), and the jump
`jmp sw.target t` has a simulation at it (`jump`); and along the slow arm, the allocation
`let a := ctor info args` reaches `allocatedFact` (`allocated`), its scalar stores keep it
(`scalarFact`, `usizeFact`) and the jump `jmp sw.target a` has a simulation at it (`slowJump`).
The jumps of both arms run under the continuation of the `if` followed by the tail
(`afterSourceSeq clightTail executionContinuation`). The other premises are those of
`countedReuseSwitchRecursive`. The `if` is
`countedScalarIfTailRecursive` at the arm facts `armFact alt.getCode`, the fast arm
`countedReuseFastArmRecursive` at `armFact`, the slow arm
`countedReferenceConstructorLetStripRecursiveWith` from `armFact` to `allocatedFact`. It is
`countedReuseSwitchTailRecursiveWith` at the premise `True`.
-/
theorem countedReuseSwitchTailRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t flag : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom fuel : Nat} {fact : Runtime.State → Prop} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {clightTail : List Clight.Statement}
    {armFact : Code .impure → Runtime.State → Prop} {allocatedFact : Runtime.State → Prop}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (armsFact :
      ∀ {source : Runtime.State} {byte : UInt8} {code : Code .impure}, fact source →
        source.read flag = some (.scalar (.uint8 byte)) →
          selectAlt? byte.toNat alternatives = some code → armFact code source)
    (tagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : Runtime.State} {value : Runtime.Value},
        armFact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → armFact code later)
    (taggedCounted :
      ∀ {tag : Nat} {code : Code .impure} {source : Runtime.State},
        armFact (.setTag t tag code) source → source.CountedAt t)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        armFact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → armFact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        armFact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → armFact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        armFact (.oset t index value next) source → source.CountedAt t)
    (allocated :
      ∀ {next : Code .impure} {state evaluatedState : Runtime.State} {value : Runtime.Value},
        armFact (.let sw.alloc next) state →
          EvalLet (Runtime.model primitives) state sw.alloc.type sw.alloc.value evaluatedState
              value →
            allocatedFact ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value))
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        allocatedFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            allocatedFact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        allocatedFact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            allocatedFact later)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
          headroom (armFact (.jmp sw.target args)) (.jmp sw.target args) root)
    (slowJump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.alloc.fvarId] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
          headroom allocatedFact (.jmp sw.target args) root)
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.cases (.mk typeName resultType flag ⟨alternatives⟩)) clightTail root
      (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState]) :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedReuseSwitchTailRecursiveWith includes setterIncludes environment header tagHeader
      setters littleEndian compatibility switch flagType reference room armsFact tagged
      taggedCounted stored storedErased storedCounted allocated scalarFact usizeFact
      (extra := fun _ _ _ => True) (by unfold KeepsPreserveTarget; intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by unfold KeepsScalarStoreExtend; intros; trivial)
      (fun argsShape => LocatedRecursiveWith.withTrue_iff.mpr (jump argsShape))
      (fun argsShape => LocatedRecursiveWith.withTrue_iff.mpr (slowJump argsShape)) fits)

/--
**The reuse switch.** A `cases f` block whose alternatives `reuseSwitchOf? fuel t` reads (`sw`) has
a counted simulation from `headroom` at every fact `fact` that makes the object of `t` counted
(`counted`, `State.CountedAt`), under lexical entries anchored at `root`, when the flag `f` has the
type `UInt8` (`flagType`), the constructor of the slow arm has a field (`reference`) and room for
`headroom` (`room`), every jump
`jmp sw.target t` of the fast arm has a simulation at `True` (`jump`), every jump
`jmp sw.target a` of the slow arm, from the allocated `a`, has one (`slowJump`), and the slots of
the scalar stores of the slow arm fit (`fits`). The `if` is `countedScalarIfRecursive`, the fast
arm `countedReuseFastArmRecursive` at the fact `State.CountedAt t` and the slow arm
`countedReferenceConstructorLetStripRecursive`, whose stores end in the jump
(`ScalarSetChain.strip_eq_jmp_of_storedScalars`). Neither arm emits a join point
(`emitJoinPoints_of_storedFields`, `emitJoinPoints_of_storedScalars`). It is
`countedReuseSwitchTailRecursive` at the empty tail and the arm facts `State.CountedAt t`, which
the `setTag` and the stores of the fast arm keep (`SetTag.keepsCounted`, `ObjectSet.keepsCounted`).
-/
theorem countedReuseSwitchRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t flag : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom fuel : Nat} {fact : Runtime.State → Prop} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt t)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation
          reserved rootMemory sourceJoins sourceResult resultRelation headroom (fun _ => True)
          (.jmp sw.target args) root)
    (slowJump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.alloc.fvarId] →
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation
          reserved rootMemory sourceJoins sourceResult resultRelation headroom (fun _ => True)
          (.jmp sw.target args) root)
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.cases (.mk typeName resultType flag ⟨alternatives⟩)) root :=
  countedReuseSwitchTailRecursive (clightTail := [])
    (armFact := fun _ source => source.CountedAt t) (allocatedFact := fun _ => True) includes
    setterIncludes environment header tagHeader setters littleEndian compatibility switch flagType
    reference room (fun holds _ _ => counted holds) (fun holds _ set => holds.keep set.keepsCounted)
    (fun holds => holds) (fun holds _ _ store => holds.keep store.keepsCounted)
    (fun holds _ store => holds.keep store.keepsCounted) (fun holds => holds)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun shape valid avoids below unreserved _ _ _ _ _ located counts _ =>
      jump shape valid avoids below unreserved located counts trivial)
    (fun shape => slowJump shape) fits

/--
**The reuse join point, followed by a Clight tail, with a carried premise.** A join declaration
`jp reusejp z := reuseJoin.value` followed by the reuse switch `cases f` whose arms jump to it,
followed by `clightTail`, has a simulation at the entry premises `CountsReady headroom`, `fact`
and `extra`, at the premises of `countedReuseJoinTailRecursive`, when the body `reuseJoin.value`
has one at `bodyFact` and `extra` (`bodyRecursive`), `extra` survives the steps of the arms as in
`countedReuseSwitchTailRecursiveWith` and the jumps (`KeepsJump`, `extraJump`). The switch is
`countedReuseSwitchTailRecursiveWith` and the jumps
`JumpStructuralEnvironment.countedJumpRecursiveWith`.
-/
theorem countedReuseJoinTailRecursiveWith
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t flag : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom fuel : Nat} {fact bodyFact : Runtime.State → Prop} {typeName : Name}
    {armFact : Code .impure → Runtime.State → Prop} {allocatedFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {resultType : Expr} {alternatives : List (Alt .impure)} {reuseJoin : FunDecl .impure}
    {clightTail : List Clight.Statement}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (target : sw.target = reuseJoin.fvarId)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (armsFact :
      ∀ {source : Runtime.State} {byte : UInt8} {code : Code .impure}, fact source →
        source.read flag = some (.scalar (.uint8 byte)) →
          selectAlt? byte.toNat alternatives = some code → armFact code source)
    (tagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : Runtime.State} {value : Runtime.Value},
        armFact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → armFact code later)
    (taggedCounted :
      ∀ {tag : Nat} {code : Code .impure} {source : Runtime.State},
        armFact (.setTag t tag code) source → source.CountedAt t)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        armFact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → armFact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        armFact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → armFact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        armFact (.oset t index value next) source → source.CountedAt t)
    (allocated :
      ∀ {next : Code .impure} {state evaluatedState : Runtime.State} {value : Runtime.Value},
        armFact (.let sw.alloc next) state →
          EvalLet (Runtime.model primitives) state sw.alloc.type sw.alloc.value evaluatedState
              value →
            allocatedFact ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value))
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        allocatedFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            allocatedFact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        allocatedFact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            allocatedFact later)
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraSetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation projectionIds program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites projectionIds.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    (extraConstructor :
      ∀ {allocation laterAllocation : BlockAllocation} {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : Runtime.State} {values : List Runtime.Value}
        {value : Runtime.Value},
        sourceState.allocateConstructor sw.info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation projectionIds reserved allocation sourceState
            targetMemory) →
          (sw.info.usize = 0 → sw.info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value)
              laterMemory)
    (extraStore : KeepsScalarStoreExtend extra)
    (extraJump : KeepsJump extra)
    (fastBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          armFact (.jmp sw.target args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (slowBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.alloc.fvarId] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          allocatedFact state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom, fun _ sourceState _ => bodyFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  -- Both jumps of the switch select `reuseJoin` in the extended join environment.
  have selected :
      ∀ {declaration : FunDecl .impure},
        sourceJoins.insert reuseJoin sw.target = some declaration → declaration = reuseJoin := by
    intro declaration lookup
    have found : sourceJoins.insert reuseJoin sw.target = some reuseJoin := by
      rw [target]
      simp [JoinEnv.insert]
    exact Option.some.inj (lookup.symm.trans found)
  have jumpAt :
      ∀ {jumpFact : Runtime.State → Prop} {args : Array (Arg .impure)},
        (∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          jumpFact state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState) →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation (sourceJoins.insert reuseJoin) sourceResult resultRelation
          (.jmp sw.target args) [] root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ => jumpFact sourceState, extra]) := by
    intro jumpFact args bound
    exact structural.countedJumpRecursiveWith environment boxHeader
      (fun lookup => by
        obtain rfl := selected lookup
        exact fun holds evaluated bindings => bound holds evaluated bindings)
      extraJump
      (fun lookup => by
        obtain rfl := selected lookup
        exact fun callContinuation_eq =>
          bodyRecursive (callContinuation_eq.trans
            (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
              executionContinuation)))
  exact LocatedRecursiveWith.joinPoint
    (countedReuseSwitchTailRecursiveWith includes setterIncludes environment header tagHeader
      setters littleEndian compatibility switch flagType reference room armsFact tagged
      taggedCounted stored storedErased storedCounted allocated scalarFact usizeFact
      extraPreserve @extraSetTag @extraObjectSet extraConstructor extraStore
      (fun shape => jumpAt (fastBound shape))
      (fun shape => jumpAt (slowBound shape)) fits)

/--
**The reuse join point, followed by a Clight tail.** A join declaration
`jp reusejp z := reuseJoin.value` followed by the reuse switch `cases f` whose arms jump to it,
followed by `clightTail`, has a simulation at the root frame of `reserved` and `rootMemory`, no
invariant, the tail `clightTail`, the root `root` and the entry premises `CountsReady headroom` and
`fact`, under the premises of `countedReuseJoinRecursive` carried by the facts of the arms: the
facts `armFact` and `allocatedFact` of `countedReuseSwitchTailRecursive` along the arms, and the
binding of the parameters of `reuseJoin` by each jump gives `bodyFact` from the fact at the jump
(`fastBound`, `slowBound`). `countedReuseJoinRecursive` is the instance at `True`. The `jp` step
keeps the tail
(`LocatedRecursiveWith.joinPoint`), the switch is `countedReuseSwitchTailRecursive`, and its jumps
run under the continuation of the `if` followed by the tail, which has the call continuation of
`executionContinuation` (`Continuation.callContinuation_afterSourceSeq`). The body of a `resetjp`
join point that declares `reusejp` has such a block before the lowered join points of the body.
It is `countedReuseJoinTailRecursiveWith` at the premise `True`.
-/
theorem countedReuseJoinTailRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t flag : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom fuel : Nat} {fact bodyFact : Runtime.State → Prop} {typeName : Name}
    {armFact : Code .impure → Runtime.State → Prop} {allocatedFact : Runtime.State → Prop}
    {resultType : Expr} {alternatives : List (Alt .impure)} {reuseJoin : FunDecl .impure}
    {clightTail : List Clight.Statement}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (target : sw.target = reuseJoin.fvarId)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (armsFact :
      ∀ {source : Runtime.State} {byte : UInt8} {code : Code .impure}, fact source →
        source.read flag = some (.scalar (.uint8 byte)) →
          selectAlt? byte.toNat alternatives = some code → armFact code source)
    (tagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : Runtime.State} {value : Runtime.Value},
        armFact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → armFact code later)
    (taggedCounted :
      ∀ {tag : Nat} {code : Code .impure} {source : Runtime.State},
        armFact (.setTag t tag code) source → source.CountedAt t)
    (stored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        armFact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → armFact next later)
    (storedErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        armFact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → armFact next later)
    (storedCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        armFact (.oset t index value next) source → source.CountedAt t)
    (allocated :
      ∀ {next : Code .impure} {state evaluatedState : Runtime.State} {value : Runtime.Value},
        armFact (.let sw.alloc next) state →
          EvalLet (Runtime.model primitives) state sw.alloc.type sw.alloc.value evaluatedState
              value →
            allocatedFact ((Runtime.model primitives).write evaluatedState sw.alloc.fvarId value))
    (scalarFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        allocatedFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            allocatedFact later)
    (usizeFact :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        allocatedFact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            allocatedFact later)
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1)
    (fastBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          armFact (.jmp sw.target args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (slowBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.alloc.fvarId] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          allocatedFact state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom, fun _ sourceState _ => bodyFact sourceState])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) clightTail root
      (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState]) :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedReuseJoinTailRecursiveWith includes setterIncludes environment header tagHeader
      setters littleEndian compatibility boxHeader structural switch target flagType reference
      room armsFact tagged taggedCounted stored storedErased storedCounted allocated scalarFact
      usizeFact fits (extra := fun _ _ _ => True) (by unfold KeepsPreserveTarget; intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by unfold KeepsScalarStoreExtend; intros; trivial) (fun _ _ _ _ held => held) fastBound
      slowBound
      fun {_} callContinuation_eq {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (bodyRecursive callContinuation_eq bodyLowering))

/--
**The reuse join point.** A join declaration `jp reusejp z := reuseJoin.value` followed by the
reuse switch `cases f` that `reuseSwitchOf? fuel t` reads (`sw`) and whose arms jump to it
(`target`) has a counted simulation at every fact `fact` that makes the object of `t` counted
(`counted`), from `headroom`, under lexical entries anchored at `root`, when the premises of
`countedReuseSwitchRecursive` hold for the switch, every
binding of the parameters of `reuseJoin` by the jump of the fast arm (`fastBound`) or of the slow
arm (`slowBound`) gives `bodyFact`, and the body `reuseJoin.value` has a simulation at `bodyFact`
from `headroom` under the join environment that contains `reuseJoin`, followed by the lowered join
points of each emitted lowering of the body (`bodyRecursive`). The steps: the `jp` step
(`CountedLocatedRecursiveWith.joinPoint`), the switch (`countedReuseSwitchRecursive`) and the two
jumps (`JumpStructuralEnvironment.countedJumpRecursive`, whose selected join is `reuseJoin`). It
is `countedReuseJoinTailRecursive` at the empty tail.
-/
theorem countedReuseJoinRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {t flag : FVarId} {sw : Source.Ownership.ReuseSwitch} {root : Option LexicalRoot}
    {headroom fuel : Nat} {fact bodyFact : Runtime.State → Prop} {typeName : Name}
    {resultType : Expr} {alternatives : List (Alt .impure)} {reuseJoin : FunDecl .impure}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (header :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (target : sw.target = reuseJoin.fvarId)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (counted : ∀ {source : Runtime.State}, fact source → source.CountedAt t)
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1)
    (fastBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (slowBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.alloc.fvarId] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          bodyFact boundState)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom, fun _ sourceState _ => bodyFact sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) root :=
  countedReuseJoinTailRecursive (clightTail := [])
    (armFact := fun _ source => source.CountedAt t) (allocatedFact := fun _ => True) includes
    setterIncludes environment header tagHeader setters littleEndian compatibility boxHeader
    structural switch target flagType reference room (fun holds _ _ => counted holds)
    (fun holds _ set => holds.keep set.keepsCounted) (fun holds => holds)
    (fun holds _ _ store => holds.keep store.keepsCounted)
    (fun holds _ store => holds.keep store.keepsCounted) (fun holds => holds)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) fits
    (fun shape _ _ _ _ evaluated bindings => fastBound shape evaluated bindings)
    (fun shape _ _ _ _ evaluated bindings => slowBound shape evaluated bindings) bodyRecursive

open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reset join point whose body is a reuse join point.** A join declaration
`jp resetjp t f := decl.value; next` whose continuation is the switch that `resetSwitchOf?` reads
(`sw`) and whose body is `jp reusejp z := reuseJoin.value` followed by the reuse switch `cases f`
that `reuseSwitchOf? reuseFuel t` reads (`rsw`) and whose arms jump to `reusejp` (`value`,
`reuseTarget`) has a counted simulation at `fact`, under lexical entries anchored at `root`, from
`headroom`, when the premises of `countedResetJoinRecursive` hold for the reset switch, those of
`countedReuseJoinRecursive` hold for the reuse switch at the headroom `headroom - sw.masked.length`
that the arms of the reset switch leave (`reuseRoom`), the facts `armFact` and `allocatedFact` of
`countedReuseJoinTailRecursive` hold along the arms of the reuse switch from `bodyFact`
(`reuseArms` through `reuseUSize`), every binding of the parameters of `reuseJoin` by a jump of the
reuse switch gives `reuseFact` from the fact at the jump (`reuseFastBound`, `reuseSlowBound`), and
the body `reuseJoin.value` has a simulation at `reuseFact` from that headroom under the join
environment that contains `decl` and `reuseJoin` (`reuseBodyRecursive`). The body of `resetjp` is
`countedReuseJoinTailRecursive` followed by its own lowered join points, at the fact `bodyFact`
that the jumps into `resetjp` give.
-/
theorem countedResetReuseJoinRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {root : Option LexicalRoot} {headroom : Nat}
    {fact keptFact bodyFact : Runtime.State → Prop}
    {fastFact slowFact : Code .impure → Runtime.State → Prop}
    {reuseFuel : Nat} {t flag : FVarId} {rsw : Source.Ownership.ReuseSwitch}
    {reuseFact : Runtime.State → Prop} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {reuseJoin : FunDecl .impure}
    {armFact : Code .impure → Runtime.State → Prop} {allocatedFact : Runtime.State → Prop}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (constructor :
      ∀ {source : Runtime.State}, fact source →
        ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read sw.origin = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes)
    (kept :
      ∀ {source : Runtime.State} {object result : Runtime.Value},
        fact source → source.read sw.origin = some object →
          CertiLean.Runtime.IsShared object source source result →
            keptFact (source.write sw.check result))
    (fastEntry :
      ∀ {code : Code .impure},
        Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
          some sw.released →
        ∀ {source : Runtime.State}, keptFact source →
          CertiLean.Runtime.DeleteLive sw.origin source → fastFact code source)
    (objectType :
      ∀ {declaration : LetDecl .impure} {index : Nat} {rest : Code .impure}
        {source : Runtime.State}, declaration.value = .oproj index sw.origin →
        fastFact (.let declaration (.dec declaration.fvarId 1 true false none rest)) source →
        Direct.isObjectType declaration.type = true)
    (projected :
      ∀ {declaration : LetDecl .impure} {index : Nat} {rest : Code .impure}
        {source : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index sw.origin →
        fastFact (.let declaration (.dec declaration.fvarId 1 true false none rest)) source →
        source.read sw.origin = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        DecrementReady declaration.fvarId (source.write declaration.fvarId result))
    (released :
      ∀ {declaration : LetDecl .impure} {index : Nat} {rest : Code .impure}
        {source later : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index sw.origin →
        fastFact (.let declaration (.dec declaration.fvarId 1 true false none rest)) source →
        source.read sw.origin = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        CertiLean.Runtime.ReferenceDecrement result 1 true false none
          (source.write declaration.fvarId result) later →
        fastFact rest later)
    (slowEntry :
      ∀ {code : Code .impure},
        Source.Ownership.maskedFields decl.fvarId sw.origin sw.check fuel code = some sw.masked →
        ∀ {source : Runtime.State}, keptFact source → slowFact code source)
    (increment :
      ∀ {z : FVarId} {rest : Code .impure} {source later : Runtime.State}
        {value : Runtime.Value},
        slowFact (.inc z 1 true false rest) source → source.read z = some value →
          CertiLean.Runtime.Increment value 1 true false source later →
            CountsFit 1 source → slowFact rest later)
    (ready :
      ∀ {args : Array (Arg .impure)} {source : Runtime.State},
        args.toList = [.erased, .fvar sw.check] →
        slowFact (.dec sw.origin 1 true false none (.jmp decl.fvarId args)) source →
          DecrementReady sw.origin source)
    (slowReleased :
      ∀ {args : Array (Arg .impure)} {source later : Runtime.State} {value : Runtime.Value},
        args.toList = [.erased, .fvar sw.check] →
        slowFact (.dec sw.origin 1 true false none (.jmp decl.fvarId args)) source →
          source.read sw.origin = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            slowFact (.jmp decl.fvarId args) later)
    (room : sw.masked.length ≤ headroom)
    (fastBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar sw.origin, .fvar sw.check] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          fastFact (.jmp decl.fvarId args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) decl.params.toList values state =
            some boundState →
          bodyFact boundState)
    (slowBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.erased, .fvar sw.check] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          slowFact (.jmp decl.fvarId args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) decl.params.toList values state =
            some boundState →
          bodyFact boundState)
    (value : decl.value = .jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩)))
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel t alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (reuseRoom : 1 + (headroom - sw.masked.length) < 2 ^ 31)
    (reuseArms :
      ∀ {source : Runtime.State} {byte : UInt8} {code : Code .impure}, bodyFact source →
        source.read flag = some (.scalar (.uint8 byte)) →
          selectAlt? byte.toNat alternatives = some code → armFact code source)
    (reuseTagged :
      ∀ {tag : Nat} {code : Code .impure} {source later : Runtime.State} {value : Runtime.Value},
        armFact (.setTag t tag code) source → source.read t = some value →
          CertiLean.Runtime.SetTag value tag source later → armFact code later)
    (reuseTaggedCounted :
      ∀ {tag : Nat} {code : Code .impure} {source : Runtime.State},
        armFact (.setTag t tag code) source → source.CountedAt t)
    (reuseStored :
      ∀ {index : Nat} {valueId : FVarId} {next : Code .impure} {source later : Runtime.State}
        {object value : Runtime.Value},
        armFact (.oset t index (.fvar valueId) next) source → source.read t = some object →
          source.read valueId = some value →
          CertiLean.Runtime.ObjectSet object index value source later → armFact next later)
    (reuseStoredErased :
      ∀ {index : Nat} {next : Code .impure} {source later : Runtime.State}
        {object : Runtime.Value},
        armFact (.oset t index .erased next) source → source.read t = some object →
          CertiLean.Runtime.ObjectSet object index .erased source later → armFact next later)
    (reuseStoredCounted :
      ∀ {index : Nat} {value : Arg .impure} {next : Code .impure} {source : Runtime.State},
        armFact (.oset t index value next) source → source.CountedAt t)
    (reuseAllocated :
      ∀ {next : Code .impure} {state evaluatedState : Runtime.State} {value : Runtime.Value},
        armFact (.let rsw.alloc next) state →
          EvalLet (Runtime.model primitives) state rsw.alloc.type rsw.alloc.value evaluatedState
              value →
            allocatedFact ((Runtime.model primitives).write evaluatedState rsw.alloc.fvarId value))
    (reuseScalar :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value}
        {wordIndex offset : Nat} {type : Expr},
        allocatedFact source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            allocatedFact later)
    (reuseUSize :
      ∀ {source later : Runtime.State} {sourceObject sourceValue : Runtime.Value} {index : Nat},
        allocatedFact source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            allocatedFact later)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (reuseFastBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar t] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          armFact (.jmp rsw.target args) state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          reuseFact boundState)
    (reuseSlowBound :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar rsw.alloc.fvarId] →
        ∀ {state boundState : Runtime.State} {values : List Runtime.Value},
          allocatedFact state →
          EvalArgs (Runtime.model primitives) state args.toList values →
          bindParams (Runtime.model primitives) reuseJoin.params.toList values state =
            some boundState →
          reuseFact boundState)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin) sourceResult resultRelation
              reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady (headroom - sw.masked.length),
                  fun _ sourceState _ => reuseFact sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.jp decl next) root :=
  countedResetJoinRecursive switch projection_eq checkedProgramInput directTarget certificate
    composites_eq includes decrementRefinement exclusive objectLayout namesNodup incrementHeader
    decrementHeader boxHeader functionNames compatibility argumentsEnvironment structural
    declarationType discriminantType constructor kept (fun _ => fastEntry) objectType projected
    released slowEntry increment ready slowReleased room fastBound slowBound
    fun {_} callContinuation_eq {_ _ _ _} bodyLowering => by
      -- The body is the reuse join point, followed by the lowered join points of the body.
      generalize bodyLowering.lowering.clightJoins = clightTail
      rw [value]
      exact countedReuseJoinTailRecursive constructorIncludes setterIncludes argumentsEnvironment
        objectSetHeader tagHeader setters littleEndian compatibility boxHeader structural
        reuseSwitch reuseTarget flagType reference reuseRoom reuseArms reuseTagged
        reuseTaggedCounted reuseStored reuseStoredErased reuseStoredCounted reuseAllocated
        reuseScalar reuseUSize fits reuseFastBound reuseSlowBound
        fun reuseContinuation_eq =>
          reuseBodyRecursive (reuseContinuation_eq.trans callContinuation_eq)

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
