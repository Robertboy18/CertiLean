/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.HeapImage
public import CertiLean.Simulation.Concrete.Root

/-!
# Restarting a generated body at `_start`

After the jump of a self tail call, the body of the current function runs again from the
statements under its `_start` label, in the same Clight frame. A module runs that restart through
the exact body certificate of its function at the rebound frame. This module has the pieces it
uses:

* `BodyCertificate.bodyExecution`: an exact body certificate runs from the lowered statements
  under `_start` recorded by the placement of the emitted function;
* `ResultRelation.exists_returning`: a returned source result is related only to a
  Clight `returning` state;
* `GeneratedFunctionStateRelation.ofSameHeap`: the state relation moves to a source state with
  the same heap and allocation frontier, such as the callee frame of the bound parameters;
* `AllocationCapturedLocalRead.sourceBinding_eq`: the binding of a captured read of a local is fixed by
  the identifier agreement of the state, so `CapturedLocalReadWith.relocateLoweringState`
  re-indexes it to another lowering state that binds the same C name, such as the lowering state
  at `_start`;
* `AllocationCapturedLocalRead.relocateToOrigin`: a captured read moves to the lowering state of an
  origin of the local, such as the origin of a parameter at `_start`.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.DeclarationSimulation

/--
An exact body certificate runs from the lowered statements under the `_start` label of the
emitted function, in the certificate's frame, to the target state of its recursive simulation.
-/
theorem BodyCertificate.bodyExecution
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {entryLocals : ClightSemantics.LocalEnvironment model}
    {entryTemps : ClightSemantics.TempEnvironment model}
    {outerMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {emitted :
      EmittedFunctionStartPlacement directContext code clightContext
        lowered continuation}
    (certificate :
      BodyCertificate resultRelation directContext clightContext
        functionEntry lowered continuation entryLocals entryTemps outerMemory
        sourceJoins sourceState code sourceResult emitted) :
    ∃ traces,
      ClightSemantics.Steps model functionEntry
        (.executing lowered.function
          (Clight.Statement.sourceSeq emitted.bodyStatements) continuation
          entryLocals entryTemps outerMemory)
        traces certificate.recursive.simulation.targetState := by
  have body_eq : certificate.generated.body = emitted.body :=
    Except.ok.inj
      (certificate.generated.bodyEmission.symm.trans emitted.bodyEmission)
  have lowering := certificate.generated.bodyLowering
  rw [body_eq, certificate.bodyInitialLoweringState_eq, emitted.bodyLowering]
    at lowering
  have statements_eq :
      emitted.bodyStatements = certificate.generated.labelBodyStatements :=
    congrArg Prod.fst (Except.ok.inj lowering)
  rw [statements_eq, certificate.generated.bodyShape]
  exact ⟨_, certificate.recursive.simulation.targetExecution⟩

end CertiLean.EmitC.Simulation

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- A returned source result is related only to a Clight `returning` state, whose continuation is
the return continuation. -/
theorem ResultRelation.exists_returning
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {returnContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceValue : Runtime.Value}
    {sourceState : Runtime.State}
    {targetState : ClightSemantics.State (clightModel program runtime)}
    (related :
      ResultRelation program runtime primitives projectionIds
        returnContinuation targetLocals rootAllocation
        (.returned sourceValue sourceState) targetState) :
    ∃ targetValue finalMemory,
      targetState = .returning targetValue returnContinuation finalMemory ∧
        ∃ finalAllocation,
          rootAllocation.Extends finalAllocation ∧
            AllocationStateRelation projectionIds (LocalBlock targetLocals)
              finalAllocation sourceState finalMemory ∧
            finalAllocation.ValueRelation sourceValue targetValue := by
  cases targetState with
  | returning targetValue continuation finalMemory =>
      obtain ⟨rfl, rest⟩ := related
      exact ⟨targetValue, finalMemory, rfl, rest⟩
  | _ => exact related.elim

/-- The state relation of a generated function holds at every source state with the same heap
and allocation frontier: it does not read the source locals. -/
theorem GeneratedFunctionStateRelation.ofSameHeap
    {ids : ProjectionHeaderClight.Identifiers}
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation}
    {source other : Runtime.State}
    {memory : Memory.State}
    (relation :
      GeneratedFunctionStateRelation ids composites locals allocation source memory)
    (heap_eq : other.heap = source.heap)
    (next_eq : other.next = source.next) :
    GeneratedFunctionStateRelation ids composites locals allocation other memory :=
  ⟨relation.runtime.ofSameHeap heap_eq next_eq, relation.callerLocals⟩

/-- The binding of a captured read is fixed by the emission of the local, the translation of its
type and the identifier of its C name, when the lowering state's bindings carry the identifiers
of their C names. -/
theorem AllocationCapturedLocalRead.sourceBinding_eq
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (agree :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    {binding : ToClight.LocalBinding}
    {surfaceType : Surface.CType}
    (emission :
      directContext.local argumentId =
        .ok (.local binding.sourceName surfaceType))
    (translation :
      ToClight.ofType LP64ClightContext.context surfaceType = .ok binding.type)
    (identifier :
      LP64ClightContext.context.identifier binding.sourceName =
        some binding.identifier)
    (kind : binding.kind = .variable) :
    read.sourceName = binding.sourceName ∧ read.sourceBinding = binding := by
  have emitted := read.argumentEmission.symm.trans emission
  injection emitted with emitted
  injection emitted with name_eq type_eq
  have bindingName := ToClight.findLocal?_sourceName_eq read.sourceBindingLookup
  have bindingIdentifier := agree read.sourceBindingLookup
  have bindingType := read.sourceTypeTranslation
  rw [type_eq, translation] at bindingType
  rw [name_eq, identifier] at bindingIdentifier
  have bindingKind := read.sourceKind
  refine ⟨name_eq, ?_⟩
  revert bindingName bindingIdentifier bindingType bindingKind
  generalize read.sourceBinding = found
  intro bindingName bindingIdentifier bindingType bindingKind
  cases found
  cases binding
  simp only at bindingName bindingIdentifier bindingType bindingKind kind
  injection bindingIdentifier with bindingIdentifier
  injection bindingType with bindingType
  subst bindingName bindingIdentifier bindingType
  simp only at name_eq
  rw [name_eq, bindingKind, kind]

/-- A captured read of a local moves to the lowering state of an origin of the local, when both
lowering states carry the identifiers of their C names: the binding of the read is the binding of
the origin (`sourceBinding_eq`), which the origin's lowering state resolves. -/
def AllocationCapturedLocalRead.relocateToOrigin
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {directContext : Direct.Context}
    {loweringState originState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (agree :
      loweringState.SourceIdentifiersAgree LP64ClightContext.context)
    (origin :
      EmitC.Simulation.LocalBindingOrigin directContext LP64ClightContext.context
        originState argumentId)
    (originAgree :
      originState.SourceIdentifiersAgree LP64ClightContext.context) :
    AllocationCapturedLocalRead program runtime directContext originState
      targetLocals targetTemps allocation memory argumentId sourceValue :=
  read.relocateLoweringState (by
    have name_eq := ToClight.findLocal?_sourceName_eq origin.bindingLookup
    obtain ⟨readName, readBinding⟩ :=
      read.sourceBinding_eq agree (binding := origin.binding)
        (by rw [name_eq]; exact origin.localEmission) origin.typeTranslation
        (by rw [name_eq]; exact originAgree origin.bindingLookup) origin.variableKind
    rw [readName, readBinding, name_eq]
    exact origin.bindingLookup)

end CertiLean.CompCert.V318.Concrete.Runtime
