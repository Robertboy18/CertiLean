/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Program.InitMem.Preserved
import CertiLean.Simulation.Concrete.Let.Nat
import CertiLean.Simulation.Region

/-!
# Concrete entry relations

The invariants retained at every recursive entry of the concrete proof, the world
relation combined with the compiler certificates, located entries, and entries
framed by the complete-program local frame.
-/

/-!
## Recursive world-indexed entries

This module packages the invariants retained at every recursive entry of the
concrete pre-`SimplLocals` Clight1 proof. It follows the compiler's
existing recursive invariant, while replacing the fixed runtime relation and
captured reads with their evolving `BlockAllocation` counterparts.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Invariant at one recursive concrete entry. -/
structure AllocationEntryInvariant
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (root : Option LexicalRoot := none) : Prop where
  state :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation sourceState targetMemory
  lexicalEntry :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        function.returnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root)
  localEntry :
    JumpLocalEntry (clightModel program runtime)
      LP64ClightContext.context directContext function loweringState
      targetLocals
  currentParameterLocals :
    FunctionParameterLocalBoundary directContext
      LP64ClightContext.context function loweringState
      (directContext.currentParameters.toList.filter
        fun parameter => !parameter.type.isVoid)
  returnsReady :
    ReturnReadiness directContext function.returnType code
  partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.Environment directContext
      LP64ClightContext.context function sourceJoins code

namespace AllocationEntryInvariant

/--
Re-establish the recursive invariant after an exact target operation supplies
the later world, source state, target memory, and lexical entry.
-/
theorem afterTargetStep
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {initialAllocation finalAllocation : BlockAllocation}
    {initialMemory finalMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {initialSourceState finalSourceState : Runtime.State}
    {initialCode finalCode : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext function initialLoweringState targetLocals initialTemps
        initialAllocation initialMemory sourceJoins initialSourceState initialCode root)
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals finalAllocation finalSourceState finalMemory)
    (lexicalEntry :
      Nonempty
        (AllocationLexicalEntry program runtime directContext
          function.returnType finalLoweringState targetLocals finalTemps
          finalAllocation finalMemory sourceJoins finalSourceState finalCode root))
    (returnsReady :
      ReturnReadiness
        directContext function.returnType finalCode)
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment directContext
        LP64ClightContext.context function sourceJoins finalCode) :
    AllocationEntryInvariant program runtime projectionIds
      directContext function finalLoweringState targetLocals finalTemps
      finalAllocation finalMemory sourceJoins finalSourceState finalCode root where
  state := state
  lexicalEntry := lexicalEntry
  localEntry :=
    entry.localEntry.rebaseLoweringState localsEqual
  currentParameterLocals :=
    entry.currentParameterLocals.rebaseLoweringState
      (fun {name binding} initialLookup => by
        simpa only [localsEqual] using initialLookup)
  returnsReady := returnsReady
  partialApplicationLocalsReady := partialApplicationLocalsReady

/--
Transport an entry through lowering that preserves all existing generated
local lookups and proves identifier agreement for the resulting state.
-/
theorem afterLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {initialCode finalCode : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext function initialLoweringState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState initialCode root)
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals = some binding →
          ToClight.findLocal? name finalLoweringState.locals = some binding)
    (finalAgreement :
      finalLoweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (lexicalEntry :
      Nonempty
        (AllocationLexicalEntry program runtime directContext
          function.returnType finalLoweringState targetLocals targetTemps allocation
          targetMemory sourceJoins sourceState finalCode root))
    (returnsReady :
      ReturnReadiness
        directContext function.returnType finalCode)
    (partialApplicationLocalsReady :
      PartialApplicationLocalReadiness.Environment directContext
        LP64ClightContext.context function sourceJoins finalCode) :
    AllocationEntryInvariant program runtime projectionIds
      directContext function finalLoweringState targetLocals targetTemps allocation
      targetMemory sourceJoins sourceState finalCode root where
  state := entry.state
  lexicalEntry := lexicalEntry
  localEntry :=
    entry.localEntry.rebaseLoweringStateWithAgreement finalAgreement
  currentParameterLocals :=
    entry.currentParameterLocals.rebaseLoweringState preservesLocal
  returnsReady := returnsReady
  partialApplicationLocalsReady := partialApplicationLocalsReady

/--
Advance the recursive invariant through one join declaration. The continuation
keeps the current concrete state while the lexical tables register the exact
join body for a later jump.
-/
theorem afterJoinPoint
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : FunDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext function loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.jp declaration next) root)
    (declarationLocals :
      GeneratedJoinParameterLocalBoundary
        LP64ClightContext.context loweringState declaration.params.toList) :
    AllocationEntryInvariant program runtime projectionIds
      directContext function loweringState targetLocals targetTemps allocation
      targetMemory (sourceJoins.insert declaration) sourceState next root := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  exact {
    state := entry.state
    lexicalEntry :=
      lexicalEntry.joinPoint declarationLocals
        entry.returnsReady.joinPoint_body
    localEntry := entry.localEntry
    currentParameterLocals := entry.currentParameterLocals
    returnsReady := entry.returnsReady.joinPoint_next
    partialApplicationLocalsReady :=
      entry.partialApplicationLocalsReady.joinPoint
  }

/--
The small-natural execution advances the complete recursive
entry invariant to the let continuation.
-/
theorem afterNaturalLet
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {value : Nat}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryInvariant program runtime projectionIds
        directContext caller loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState (.let declaration next) root)
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation targetLocals targetTemps
        allocation sourceState initialMemory destination fresh value) :
    AllocationEntryInvariant program runtime projectionIds directContext
      caller fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord value)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged value)) next root := by
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have childLexicalEntry :=
    execution.afterLexicalEntry lexicalEntry
      entry.localEntry.loweringIdentifiers
      entry.localEntry.localNamesInjective
      entry.localEntry.localBlocksInjective
  exact
    entry.afterTargetStep
      (ToClight.freshTemporary_preserves_locals
        LP64ClightContext.context
        (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
        loweringState fresh.finalState fresh.identifier fresh.lower)
      execution.targetExecution.finalRelation
      childLexicalEntry
      entry.returnsReady.letDecl_next
      (entry.partialApplicationLocalsReady.mapCurrent
        (fun ⟨ready⟩ => ⟨ready.letDecl_next⟩))

end AllocationEntryInvariant

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Recursive world-indexed relation

This module combines the concrete world-indexed runtime invariant with the
compiler certificates retained at every recursive entry:

* checked emission and Clight lowering of the exact current basic block;
* generated-local providers for declarations still ahead on that block.

The relation is independent of statement placement. A separate located layer
adds occurrence inside the complete generated Clight function.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- Recursive relation before generated-function placement is added. -/
structure AllocationEntryRelation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (root : Option LexicalRoot := none) : Prop where
  invariant :
    AllocationEntryInvariant program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState code root
  checkedLowering :
    CheckedBasicBlockLowering directContext LP64ClightContext.context
      loweringState code
  declaredLocals :
    DeclaredLocals directContext LP64ClightContext.context
      loweringState code

namespace AllocationEntryRelation

section Projections

/-! The projections of `AllocationEntryRelation`, at every program, runtime, entry state and
root. -/

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        function loweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState code root)

include entry

/-- Recover the exact lexical certificate carried by the recursive relation. -/
theorem lexicalEntry :
    Nonempty
      (AllocationLexicalEntry program runtime directContext
        function.returnType loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState code root) :=
  entry.invariant.lexicalEntry

/-- The emitter succeeds on the exact current recursive block. -/
theorem emissionReady :
    BasicBlockEmissionReady directContext code :=
  entry.checkedLowering.emissionReady

/-- Recover the generated-local provider for ordinary let declarations. -/
theorem declaredLetLocals :
    DeclaredLetLocals directContext LP64ClightContext.context
      loweringState code :=
  entry.declaredLocals.lets

end Projections

/-- Recover the exact generated destination of the leading non-tail let. -/
theorem leadingLetLocal
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        function loweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false) :
    Nonempty
      (LetLocal directContext LP64ClightContext.context
        loweringState declaration) := by
  have notTailProp :
      ¬Direct.isTailCall directContext (.let declaration next) := by
    simp only [notTail, Bool.false_eq_true, not_false_eq_true]
  rcases
      DeclaredLetLocals.head entry.declaredLetLocals notTailProp with
    ⟨generatedLocal⟩
  rcases entry.lexicalEntry with ⟨lexicalEntry⟩
  have resolverReady :
      NameReadiness.LetResolverReady directContext declaration := by
    cases lexicalEntry.cNamesReady with
    | letDecl resolverReady _ =>
        exact resolverReady
  exact
    ⟨LetLocal.ofGenerated generatedLocal resolverReady⟩

/--
Advance the complete recursive relation of `let x := v; next` to one of `next` through any
emitted prefix of the `let`, at every program, runtime, prefix and entry: from the emission
`prefixEmission` of the `let` as `surfacePrefix`, its lowering `prefixLowering` from the entry
lowering state `initialState` to `finalState`, which keeps every local lookup and variable of
`initialState`, and the recursive invariant `invariant` of `next` at `finalState`, the relation
holds at `next` with the same target state as `invariant`.
-/
theorem afterLetPrefix
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialState finalState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation finalAllocation : BlockAllocation}
    {targetMemory finalMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState finalSource : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {surfacePrefix : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        function initialState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (prefixLowering :
      (ToClight.lowerStatements LP64ClightContext.context surfacePrefix).run
          initialState =
        .ok (clightPrefix, finalState))
    (preservesLocal :
      ∀ {name binding},
        ToClight.findLocal? name initialState.locals = some binding →
          ToClight.findLocal? name finalState.locals = some binding)
    (preservesVariable :
      ∀ {item}, item ∈ initialState.variables → item ∈ finalState.variables)
    (invariant :
      AllocationEntryInvariant program runtime projectionIds directContext
        function finalState targetLocals finalTemps finalAllocation finalMemory
        sourceJoins finalSource next root) :
    AllocationEntryRelation program runtime projectionIds directContext
      function finalState targetLocals finalTemps finalAllocation finalMemory
      sourceJoins finalSource next root := by
  obtain
      ⟨emitted, childSurface, readyEmission, childEmission, parentEmission⟩ :=
    entry.emissionReady.ordinaryLet notTail
  obtain rfl : emitted = surfacePrefix :=
    Except.ok.inj (readyEmission.symm.trans prefixEmission)
  exact {
    invariant
    checkedLowering :=
      entry.checkedLowering.afterPrefix parentEmission childEmission
        prefixLowering
    declaredLocals :=
      DeclaredLocals.rebaseLoweringState preservesLocal preservesVariable
        (DeclaredLocals.letNext entry.declaredLocals
          (by simp only [notTail, Bool.false_eq_true, not_false_eq_true]))
  }

/--
Advance the complete recursive relation through the exact small-natural let
prefix.

The child lowering and declaration providers are derived from the parent
certificates and the checked singleton call lowering retained by the
execution.
-/
theorem afterNaturalLet
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {caller : Clight.Function}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {sourceJoins : JoinEnv}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {value : Nat}
    {root : Option LexicalRoot}
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        caller loweringState targetLocals targetTemps allocation initialMemory
        sourceJoins sourceState (.let declaration next) root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds caller continuation targetLocals targetTemps
        allocation sourceState initialMemory destination fresh value) :
    AllocationEntryRelation program runtime projectionIds directContext
      caller fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord value)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged value)) next root := by
  exact
    entry.afterLetPrefix notTail execution.lowering.prefixEmission
      execution.lowering.prefixLowering
      (fun lookup => by
        simpa [ToClight.FreshTemporaryCertificate.finalState] using lookup)
      (fun member => by
        simpa [ToClight.FreshTemporaryCertificate.finalState] using member)
      (entry.invariant.afterNaturalLet execution)

end AllocationEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Located world-indexed entries

The world-indexed recursive relation records runtime state and exact lowering.
This module additionally locates that lowering inside the complete generated
Clight function. The occurrence certificate supplies enclosing-function
membership for generated locals and transports across exact emitted prefixes.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The simulation relation at a source basic block, placed in its generated Clight
function. `entry` is `AllocationEntryRelation`: the world-indexed runtime
invariant between the source state, join environment and `code` and the target
locals, temporaries and memory, the checked lowering of `code` from
`loweringState`, and the providers of its declared locals. `codeRegion` is a
`CodeRegion` for some region continuation: the statements lowered from
`code` followed by `clightTail`, and the lowered join-point tails of `code`,
occur in the body of `function`; the labels involved are duplicate-free; the
variables and string entries left by the block lowering are in the initial state
of the join-tail lowering; and those left by the join-tail lowering belong to
`function` and `functionStringTable`.
-/
structure LocatedEntryRelation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (clightTail : List Clight.Statement)
    (root : Option LexicalRoot := none) : Prop where
  entry :
    AllocationEntryRelation program runtime projectionIds directContext
      function loweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState code root
  codeRegion :
    Nonempty
      (Σ regionContinuation :
          ClightSemantics.Continuation (clightModel program runtime),
        CodeRegion (clightModel program runtime) directContext
          LP64ClightContext.context function functionStringTable loweringState
          functionContinuation regionContinuation code clightTail)

namespace LocatedEntryRelation

/--
Every automatic variable visible at a located entry belongs to the enclosing
generated Clight function.
-/
theorem variableMemberInFunction
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState code clightTail root)
    {item : Clight.Ident × Clight.CType}
    (member : item ∈ loweringState.variables) :
    item ∈ function.variables := by
  rcases located.codeRegion with ⟨⟨_, region⟩⟩
  exact region.entryVariableMemberInFunction member

/-- Recover the allocated block of an exact generated let destination. -/
theorem letTargetLookup
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (destination :
      LetLocal directContext LP64ClightContext.context loweringState
        declaration) :
    ∃ block,
      targetLocals destination.generatedLocal.binding.identifier =
        some (block, destination.generatedLocal.binding.type) := by
  have functionMember :
      (destination.generatedLocal.binding.identifier,
          destination.generatedLocal.binding.type) ∈ function.variables :=
    located.variableMemberInFunction destination.variableMember
  exact
    located.entry.invariant.localEntry.functionAllocation.elim (·.variableLookup
      functionMember)

/--
Every string registered by the checked lowering of one exact ordinary-let
prefix belongs to the final string table of the enclosing generated function.
-/
theorem stringMemberAfterLetPrefixInFunctionTable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {surfacePrefix : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        initialLoweringState targetLocals targetTemps allocation targetMemory
        sourceJoins sourceState (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (prefixLowering :
      (ToClight.lowerStatements LP64ClightContext.context
          surfacePrefix).run initialLoweringState =
        .ok (clightPrefix, finalLoweringState))
    (prefixLabelsEmpty :
      Clight.StatementList.declaredLabels clightPrefix = [])
    {registeredEntry : String × Clight.Ident}
    (member :
      registeredEntry ∈ finalLoweringState.stringTable.entries) :
    registeredEntry ∈ functionStringTable.entries := by
  obtain
      ⟨actualPrefix, childSurface, actualPrefixEmission, childEmission,
        parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  have prefixShape :
      surfacePrefix = actualPrefix :=
    Except.ok.inj (prefixEmission.symm.trans actualPrefixEmission)
  subst actualPrefix
  rcases located.codeRegion with ⟨⟨_regionContinuation, region⟩⟩
  have childJoinEmission :
      Direct.emitJoinPoints directContext next =
        .ok region.joinLowering.surfaceStatements := by
    simpa only [Direct.emitJoinPoints] using region.joinLowering.emission
  exact
    region.stringMemberAfterPrefixInFunctionTable
      parentEmission childEmission childJoinEmission prefixLowering
      prefixLabelsEmpty member

/--
Advance a located entry of `let x := v; next` to a located entry of `next` through any emitted
prefix of the `let` that declares no labels, at every program, runtime, prefix and entry: from
the emission `prefixEmission` of the `let` as `surfacePrefix`, its lowering `prefixLowering`
from the entry lowering state to `finalState` and the recursive relation `entry` of `next` at
`finalState`, the located relation holds at `next` in the same function, continuation and Clight
tail.
-/
theorem afterLetPrefix
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {initialState finalState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps finalTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation finalAllocation : BlockAllocation}
    {targetMemory finalMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState finalSource : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {surfacePrefix : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext function
        functionStringTable functionContinuation initialState targetLocals targetTemps
        allocation targetMemory sourceJoins sourceState (.let declaration next) clightTail
        root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (prefixLowering :
      (ToClight.lowerStatements LP64ClightContext.context surfacePrefix).run
          initialState =
        .ok (clightPrefix, finalState))
    (labelsEmpty : Clight.StatementList.declaredLabels clightPrefix = [])
    (entry :
      AllocationEntryRelation program runtime projectionIds directContext
        function finalState targetLocals finalTemps finalAllocation finalMemory
        sourceJoins finalSource next root) :
    LocatedEntryRelation program runtime projectionIds directContext function
      functionStringTable functionContinuation finalState targetLocals finalTemps
      finalAllocation finalMemory sourceJoins finalSource next clightTail root := by
  obtain
      ⟨emitted, childSurface, readyEmission, childEmission, parentEmission⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  obtain rfl : emitted = surfacePrefix :=
    Except.ok.inj (readyEmission.symm.trans prefixEmission)
  rcases located.codeRegion with ⟨⟨regionContinuation, region⟩⟩
  rcases
      region.afterPrefix parentEmission childEmission
        (by simpa only [Direct.emitJoinPoints] using region.joinLowering.emission)
        prefixLowering labelsEmpty with
    ⟨childRegion⟩
  exact { entry, codeRegion := ⟨⟨regionContinuation, childRegion⟩⟩ }

/--
Advance a located entry through the exact generated small-natural call and
assignment statement.

The runtime relation evolves to the later helper-allocation world, while the
generated-code occurrence remains in the same enclosing function and
continuation.
-/
theorem afterNaturalLet
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState
        declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {value : Nat}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds function executionContinuation targetLocals
        targetTemps allocation sourceState initialMemory destination fresh value) :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord value)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged value)) next
      clightTail root := by
  exact
    located.afterLetPrefix notTail execution.lowering.prefixEmission
      execution.lowering.prefixLowering
      (by
        simp [Clight.StatementList.declaredLabels,
          Clight.Statement.declaredLabels, literalCallClightStatement])
      (located.entry.afterNaturalLet notTail execution)

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Located entries with a complete-program local frame

Runtime calls that inspect generated globals need more than the recursive
world relation: they also need the initialized complete-program memory to
remain intact beneath the current automatic-local frame. This module packages
that orthogonal memory fact with an exact located recursive entry.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
A located recursive entry together with preservation of initialized
globals beneath all current automatic locals.
-/
structure FramedLocatedEntryRelation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (targetMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (code : Code .impure)
    (clightTail : List Clight.Statement)
    (root : Option LexicalRoot := none) : Type where
  located :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      loweringState targetLocals targetTemps allocation targetMemory sourceJoins
      sourceState code clightTail root
  frame :
    Global.ProgramLocalFrameBaseline program runtime targetLocals targetMemory

namespace FramedLocatedEntryRelation

/--
Advance a framed located entry through one small-natural statement. The
unsigned helper preserves all existing blocks, and the final write touches only
the generated destination local, so the complete-program global baseline
remains available at the child.
-/
def afterNaturalLet
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    {header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {initialMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {clightTail : List Clight.Statement}
    {destination :
      LetLocal directContext LP64ClightContext.context loweringState
        declaration}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        loweringState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {value : Nat}
    (entry :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (execution :
      Clight1NaturalLetExecution program runtime primitives
        header projectionIds function executionContinuation targetLocals
        targetTemps allocation sourceState initialMemory destination fresh value) :
    FramedLocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord value)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged value)) next
      clightTail where
  located := entry.located.afterNaturalLet notTail execution
  frame :=
    (entry.frame.preserve execution.targetExecution.callPreservation).assignLocal
      execution.targetExecution.destinationLookup
      (by
        simpa [ToClight.localExpr, destination.generatedLocal.kind,
          Clight.Expr.typeOf, clightModel] using
            execution.targetExecution.assignment.assignResult)

end FramedLocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Recursive entry relation for world-indexed execution

The generic execution induction requires one fixed relation for every
recursive source program point. Concrete execution may extend the allocation
world, while the generated function's automatic-local environment remains
fixed. This relation therefore:

* fixes the complete generated-function local environment;
* existentially records a current world extending the root world;
* retains the exact generated-code region for the current source block; and
* preserves initialized complete-program memory beneath the local frame.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The strong recursive relation used by complete world-indexed
execution, with lexical entries anchored at `root`.
-/
def AllocationRecursiveEntryRelation
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (functionLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (root : Option LexicalRoot) :
    RecursiveEntryRelation (Runtime.model primitives)
      (clightModel program runtime) :=
  fun loweringState _ targetLocals targetTemps targetMemory sourceJoins
      sourceState code _ clightTail =>
    targetLocals = functionLocals ∧
      ∃ current,
        rootAllocation.Extends current ∧
          Nonempty
            (FramedLocatedEntryRelation program runtime
              projectionIds directContext lowered.function
              lowered.stringTable functionContinuation loweringState
              targetLocals targetTemps current targetMemory sourceJoins
              sourceState code clightTail root)

namespace AllocationRecursiveEntryRelation

/-- Introduce one framed located entry whose world extends the root world. -/
theorem ofFramed
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {functionLocals targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation current : BlockAllocation}
    {loweringState : ToClight.State}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (locals_eq : targetLocals = functionLocals)
    (allocationExtension : rootAllocation.Extends current)
    (entry :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext lowered.function lowered.stringTable
        functionContinuation loweringState targetLocals targetTemps
        current targetMemory sourceJoins sourceState code clightTail root) :
    AllocationRecursiveEntryRelation program runtime primitives
      projectionIds directContext lowered functionContinuation functionLocals
      rootAllocation root loweringState executionContinuation targetLocals targetTemps
      targetMemory sourceJoins sourceState code sourceResult clightTail :=
  ⟨locals_eq, current, allocationExtension, ⟨entry⟩⟩

end AllocationRecursiveEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
