/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Entry
public import CertiLean.Simulation.Program

/-!
# Concrete small-natural edges and the `lean_box` program environment

The edges of natural literals below `UInt32.size`, framed and in complete-program form, and the
translation-unit evidence (`ErasedLetProgramEnvironment`) that resolves the source-stage
`lean_box` of a generated function. The boxed-scalar edges that use it, including the erased
lets, are in `Concrete/Let/BoxedScalar.lean`.
-/

@[expose] public section

/-!
## The `size_t` argument of `lean_box(0)`
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
The concrete LP64 zero literal converts to the exact `size_t` parameter type
used by source-stage `lean_box`.
-/
theorem clight1BoxZeroLiteralSizeCastAvailable
    (program : CheckedProgram)
    (runtime : Runtime.Interface) :
    BoxExecution.ZeroLiteralSizeCastAvailable
      (clightModel program runtime) LP64ClightContext.context := by
  intro memory
  exact ⟨.long Word64.zero, rfl⟩

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## The complete-program `lean_box` environment

This module discharges the translation-unit premises of the world-indexed
boxed-scalar edges. The exact complete generated program supplies global
resolution; concrete CompCert laws supply function classification; emission
supplies non-shadowing of the source-stage `lean_box` helper.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
Translation-unit evidence shared by every recursive occurrence in one exact
generated function at the runtime layer `runtime`: the checked program's input
is the certified program, `directContext` is the function's direct context, and
the emitted function-name certificate holds for `function`. The boxed-scalar and
small-natural lets use it directly; `ReferenceConstructorProgramEnvironment` is
it at the constructor runtime layer.
-/
structure ErasedLetProgramEnvironment
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (functionDeclaration : Decl .impure)
    (directContext : Direct.Context)
    (function : Clight.Function) : Type where
  checkedProgramInput :
    program.input = certified.program
  directContext_eq :
    directContext = {
      resolved.context runtimeBoundary with
      currentFunction := functionDeclaration.name
      currentParameters := functionDeclaration.params
    }
  functionNames :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel program runtime)
      (clightContext := LP64ClightContext.context)
      directContext function

namespace ErasedLetProgramEnvironment

/-- Resolve the exact source-stage `lean_box` target at one recursive entry. -/
def resolvedTarget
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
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
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime
        projectionIds directContext function functionStringTable
        functionContinuation loweringState targetLocals targetTemps allocation
        initialMemory sourceJoins sourceState code clightTail root) :
    Clight1.BoxCallExecution.ResolvedTarget
      (clightModel program runtime) targetLocals targetTemps initialMemory
      LP64ClightContext.context header := by
  apply
    Clight1.BoxCallExecution.resolvedTarget certified header
  · rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime initialMemory
  · exact functionClassification program runtime
  · exact located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (environment.functionNames.runtimeIdentifierAbsent
        Clight1.BoxHeader.boxName header.boxIdentifier
        BoxFunctionNames.boxGeneratedNameSeparation header.runtime.initialization.boxIdentifier_eq))

end ErasedLetProgramEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## World-indexed small-natural let edges

This module packages the exact non-tail natural-literal edge below
`UInt32.size` used by the world-indexed induction. Starting from a
located recursive entry, it derives the emitted destination local, its
allocated Clight block, the concrete LP64 fresh temporary, the source and
target execution, and the located child entry.

Target compatibility, literal refinement, and complete-program resolution of
`lean_unsigned_to_nat` remain explicit here. They are translation-unit and
runtime-interface facts discharged by the complete-program assembly layer.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
All source, lowering, target-execution, and recursive-entry witnesses for one
non-tail `.let ... := .lit (.nat value)` edge below `UInt32.size`.
-/
structure NaturalLetEdge
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (value : Nat)
    (clightTail : List Clight.Statement)
    (root : Option LexicalRoot := none) : Type where
  destination :
    LetLocal directContext LP64ClightContext.context loweringState
      declaration
  fresh :
    ToClight.FreshTemporaryCertificate LP64ClightContext.context
      loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  execution :
    Clight1NaturalLetExecution program runtime primitives
      header projectionIds function executionContinuation targetLocals
      targetTemps allocation sourceState initialMemory destination fresh value
  child :
    LocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      fresh.finalState targetLocals
      (targetTemps.set fresh.identifier (.long (taggedWord value)))
      execution.targetExecution.laterAllocation
      execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged value)) next clightTail root

namespace NaturalLetEdge

/--
Construct the complete world-indexed small-natural edge from an exact located
entry and the runtime/translation-unit facts needed by literal
lowering and helper resolution.
-/
theorem ofLocatedEntry
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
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
    {value : Nat}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (range : value < UInt32.size)
    (valueShape : declaration.value = .lit (.nat value))
    {evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (objectType : Direct.isObjectType declaration.type = true)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (target :
      GeneratedMainSimulation.ResolvedGlobalCallTarget
        (clightModel program runtime) targetLocals targetTemps initialMemory
        header.literalIds.unsignedToNat
        [RuntimeHeaderClight.uint32Type]
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)
        Clight.defaultCallingConvention)
    (targetFunction_eq :
      target.calledFunction =
        .internal
          (Clight1.LiteralHeader.unsignedToNatFunction
            LP64ClightContext.context header.literalIds)) :
    Nonempty
      (NaturalLetEdge program runtime primitives header
        projectionIds directContext function functionStringTable
        functionContinuation executionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next value clightTail root) := by
  rcases located.entry.leadingLetLocal notTail with ⟨destination⟩
  obtain ⟨destinationBlock, destinationLookup⟩ :=
    located.letTargetLookup destination
  let fresh :=
    LP64ClightContext.freshIdentifierSupply.certificate loweringState
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
  obtain
      ⟨surfacePrefix, _, prefixEmission, _, _⟩ :=
    located.entry.emissionReady.ordinaryLet notTail
  rcases
      clight1NaturalLetExecution certified program runtime
        primitives checkedProgramInput header projectionIds function
        executionContinuation located.entry.invariant.state
        literalRefinement range valueStep target targetFunction_eq destination
        fresh valueShape prefixEmission compatibility objectType
        destinationBlock destinationLookup with
    ⟨execution⟩
  exact ⟨{
    destination
    fresh
    execution
    child := located.afterNaturalLet notTail execution
  }⟩

end NaturalLetEdge

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Framed world-indexed small-natural let edges

The ordinary small-natural edge records the exact source and Clight execution
and its located recursive child. This module additionally carries the
complete-program local-frame baseline needed by later runtime calls that read
generated string globals.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
A complete small-natural edge whose recursive child retains the initialized
complete-program memory below the generated local frame.
-/
structure FramedNaturalLetEdge
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (initialMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceState : Runtime.State)
    (declaration : LetDecl .impure)
    (next : Code .impure)
    (value : Nat)
    (clightTail : List Clight.Statement) : Type where
  edge :
    NaturalLetEdge program runtime primitives header
      projectionIds directContext function functionStringTable
      functionContinuation executionContinuation loweringState targetLocals
      targetTemps allocation initialMemory sourceJoins sourceState declaration next
      value clightTail
  child :
    FramedLocatedEntryRelation program runtime projectionIds
      directContext function functionStringTable functionContinuation
      edge.fresh.finalState targetLocals
      (targetTemps.set edge.fresh.identifier (.long (taggedWord value)))
      edge.execution.targetExecution.laterAllocation
      edge.execution.targetExecution.finalMemory sourceJoins
      (sourceState.write declaration.fvarId (.tagged value)) next clightTail

namespace FramedNaturalLetEdge

/-- Add the preserved complete-program frame to an ordinary small-natural edge. -/
def ofEdge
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
    {value : Nat}
    {clightTail : List Clight.Statement}
    (located :
      FramedLocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false)
    (edge :
      NaturalLetEdge program runtime primitives header
        projectionIds directContext function functionStringTable
        functionContinuation executionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration next
        value clightTail) :
    FramedNaturalLetEdge program runtime primitives header
      projectionIds directContext function functionStringTable
      functionContinuation executionContinuation loweringState targetLocals
      targetTemps allocation initialMemory sourceJoins sourceState declaration next
      value clightTail where
  edge := edge
  child := located.afterNaturalLet notTail edge.execution

end FramedNaturalLetEdge

end CertiLean.CompCert.V318.Concrete.Runtime

/-!
## Complete-program small-natural let edges

This module discharges the translation-unit premises of the world-indexed
small-natural let edge. The exact complete generated program supplies target
compatibility and global resolution; concrete CompCert laws supply function
classification; emission supplies non-shadowing of the
source-stage `lean_unsigned_to_nat` helper.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace ErasedLetProgramEnvironment

/--
Resolve the exact source-stage `lean_unsigned_to_nat` target at one recursive
entry.
-/
def naturalResolvedTarget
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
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
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState code clightTail root) :
    GeneratedMainSimulation.ResolvedGlobalCallTarget
      (clightModel program runtime) targetLocals targetTemps initialMemory
      header.literalIds.unsignedToNat
      [RuntimeHeaderClight.uint32Type]
      (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)
      Clight.defaultCallingConvention := by
  apply
    Clight1.LiteralResolution.resolvedUnsignedTarget
      certified header
  · rw [← environment.checkedProgramInput]
    exact globalEnvironment program runtime initialMemory
  · exact functionClassification program runtime
  · exact located.entry.invariant.localEntry.functionAllocation.elim (·.localAbsent
      (environment.functionNames.runtimeIdentifierAbsent
        LiteralInlineClight.unsignedToNatName
        header.literalIds.unsignedToNat
        LiteralFunctionNames.unsignedToNatGeneratedNameSeparation
        header.inline.literalIdentifiers.unsignedToNatIdentifier_eq))

/--
Construct a complete small-natural let edge with target compatibility and
global call resolution derived from the exact complete generated program.
-/
theorem naturalLetEdge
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
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {function : Clight.Function}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext function)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projectionIds : ProjectionHeaderClight.Identifiers)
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
    {sourceState evaluatedState : Runtime.State}
    {sourceValue : Runtime.Value}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {value : Nat}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds
        directContext function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation initialMemory sourceJoins
        sourceState (.let declaration next) clightTail root)
    (range : value < UInt32.size)
    (valueShape : declaration.value = .lit (.nat value))
    (valueStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        declaration.value evaluatedState sourceValue)
    (literalRefinement :
      Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (objectType : Direct.isObjectType declaration.type = true)
    (notTail :
      Direct.isTailCall directContext (.let declaration next) = false) :
    Nonempty
      (NaturalLetEdge program runtime primitives header
        projectionIds directContext function functionStringTable
        functionContinuation executionContinuation loweringState targetLocals
        targetTemps allocation initialMemory sourceJoins sourceState declaration
        next value clightTail root) := by
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified
      environment.directContext_eq rfl
  let target :=
    environment.naturalResolvedTarget header located
  exact
    NaturalLetEdge.ofLocatedEntry certified program runtime
      primitives environment.checkedProgramInput header projectionIds located
      range valueShape valueStep literalRefinement objectType notTail
      compatibility target rfl

end ErasedLetProgramEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime

