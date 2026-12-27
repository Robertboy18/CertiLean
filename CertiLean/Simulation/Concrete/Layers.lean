/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Abi
public import CertiLean.Simulation.Concrete.Layers.Union

/-!
# Concrete call layers

Operational runtime layers that instantiate the external-call interface for the
runtime calls of reference constructors and scalar boxing, and the size arguments
of a string literal.
-/

@[expose] public section

/-!
## Operational runtime layer for reference constructors

This module gives the two external calls emitted for a reference constructor
their concrete CompCert-memory transitions:

* `lean_alloc_ctor` allocates and initializes one fresh object block; and
* `lean_ctor_set` assigns one pointer-sized object field.

The layer extends an arbitrary runtime interface.  Its only compatibility
requirement is that the base interface does not already handle an external
whose emitted name is one of these two constructor operations.  Keeping that
non-shadowing fact explicit makes inversion of the extended interface exact.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/--
Compatibility boundary for extending an existing external-call interface.

The exclusion is stated for every signature carrying the selected emitted
name, rather than only the pinned signature.  Consequently the derived
constructor laws can invert their `NamedExternal` premise without assuming
that an unrelated base rule silently handles another declaration of the same
runtime name.
-/
structure Layer (base : Runtime.Interface) : Prop where
  allocationBaseExcluded :
    ∀ {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value},
      NamedExternal LP64ClightContext.context "lean_alloc_ctor" external →
      ¬ base.externalCall external arguments memory trace result finalMemory
  setterBaseExcluded :
    ∀ {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value},
      NamedExternal LP64ClightContext.context "lean_ctor_set" external →
      ¬ base.externalCall external arguments memory trace result finalMemory

/-- Concrete constructor calls contributed by this runtime layer. -/
inductive Call
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  /-- `lean_alloc_ctor(tag, num_objs, scalar_sz)` within the bounds that `lean.h` asserts at
  `lean.h:865`: tag, object count and scalar bytes are at most `LeanMaxCtorTag`,
  `LEAN_MAX_CTOR_NUM_OBJS` and `LEAN_MAX_CTOR_SCALARS_SIZE` (lines 118, 133 and 134).
  The latter two bounds are inclusive; `LeanHeader.ctorLimits_exclusive_eq` relates them to
  the strict bounds of `RuntimeLimits.lean64` via `LeanHeader.runtimeLimits_lean64`. With
  `scalar_sz = constructorScalarBytes usizeFields scalarBytes`: one fresh object block,
  allocated and initialized (`ConstructorAllocationMemory`). Outside these bounds the call
  violates that assertion (and `m_tag` has 8 bits), and the layer has no outcome. -/
  | allocation
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {tag objectFields usizeFields scalarBytes : Nat}
      (tagFit : tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (objectFieldsFit : objectFields < RuntimeLimits.lean64.maxCtorFields)
      (scalarBytesFit :
        constructorScalarBytes usizeFields scalarBytes < RuntimeLimits.lean64.maxCtorScalarBytes)
      (external_eq :
        external =
          ConstructorAllocation.external LP64ClightContext.context)
      (arguments_eq :
        arguments =
          [constructorNaturalValue tag,
            constructorNaturalValue objectFields,
            constructorScalarSizeValue usizeFields scalarBytes])
      (trace_eq : trace = base.emptyTrace)
      (result_eq :
        result = .pointer memory.nextBlock Offset.zero)
      (transition :
        ConstructorAllocationMemory memory finalMemory tag objectFields
          usizeFields scalarBytes) :
      Call base program ids external arguments memory trace result finalMemory
  | setter
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {block : Block}
      {index : Nat}
      {argument : Value}
      (indexFit : index < UInt32.size)
      (external_eq :
        external = ObjectSet.setterExternal LP64ClightContext.context)
      (arguments_eq :
        arguments =
          [.pointer block Offset.zero,
            constructorNaturalValue index,
            argument])
      (trace_eq : trace = base.emptyTrace)
      (result_eq : result = .undefined)
      (assignment :
        Memory.assign program.composites
          ids.objectPointerType
          memory block (Layout.constructorObjectFieldOffset index)
          .full argument finalMemory) :
      Call base program ids external arguments memory trace result finalMemory

/-- Extend a runtime interface with the exact constructor operations. -/
def extend
    (base : Runtime.Interface)
    (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) :
    Runtime.Interface :=
  externalUnion base (Call base program ids)

/-- Every constructor-layer rule is an execution of the extended interface. -/
theorem call_external
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      Call base program ids external arguments memory trace result
        finalMemory) :
    (extend base program ids).externalCall external arguments memory trace
      result finalMemory :=
  Or.inr call

/-- Any concrete field assignment is exposed as the exact setter call. -/
theorem setter_of_assignment
    {base : Runtime.Interface}
    {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers}
    {memory finalMemory : Memory.State}
    {block : Block}
    {index : Nat}
    {argument : Value}
    (indexFit : index < UInt32.size)
    (assignment :
      Memory.assign program.composites
        ids.objectPointerType
        memory block (Layout.constructorObjectFieldOffset index)
        .full argument finalMemory) :
    (extend base program ids).externalCall
      (ObjectSet.setterExternal LP64ClightContext.context)
      [.pointer block Offset.zero,
        constructorNaturalValue index,
        argument]
      memory base.emptyTrace .undefined finalMemory :=
  call_external (.setter indexFit rfl rfl rfl rfl assignment)

end CertiLean.CompCert.V318.Concrete.Runtime.ConstructorRuntimeLayer

/-!
## Operational runtime layer for specialized scalar boxing

The reconstructed runtime keeps `UInt8` and `UInt16` boxing inside the
transparent `lean_box` Clight definition. This layer owns the remaining five
external boxing helpers:

* `lean_box_uint32` returns the exact odd tagged LP64 word without allocating;
* the `UInt64`, `USize`, `Float`, and `Float32` helpers perform the concrete
  fresh-block transition from `BoxedScalarAllocationMemory`.

The call relation is deliberately finite and indexed by exact CompCert
arguments. It can therefore be used both constructively by generated-call
execution and, with the non-shadowing boundary, by later runtime-law
inversion.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

open CertiLean.EmitC.Correspondence (ScalarBoxingType)

/--
Compatibility boundary for adding ownership of specialized scalar boxing.

The exclusion is by emitted operation name, so a base interface cannot handle
another declaration carrying one of the same five runtime names.
-/
structure Layer (base : Runtime.Interface) : Prop where
  baseExcluded :
    ∀ {type : ScalarBoxingType}
      (_notUInt8 : type ≠ .uint8)
      (_notUInt16 : type ≠ .uint16)
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value},
      NamedExternal LP64ClightContext.context
          type.boxOperation external →
        ¬ base.externalCall external arguments memory trace result finalMemory

/-- Concrete calls contributed by the specialized scalar-boxing layer. -/
inductive Call
    (base : Runtime.Interface) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  | uint32
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {value : UInt32}
      (external_eq :
        external =
          _root_.CertiLean.EmitC.ScalarBoxing.boxExternal
            LP64ClightContext.context .uint32)
      (arguments_eq :
        arguments = [.int value])
      (trace_eq :
        trace = base.emptyTrace)
      (result_eq :
        result = .long (taggedWord value.toNat))
      (finalMemory_eq :
        finalMemory = memory) :
      Call base external arguments memory trace result finalMemory
  | allocating
      {external : Clight.ExternalFunction}
      {arguments : List Value}
      {memory finalMemory : Memory.State}
      {trace : base.Trace}
      {result : Value}
      {scalar : AllocatingBoxedScalar}
      (external_eq :
        external =
          _root_.CertiLean.EmitC.ScalarBoxing.boxExternal
            LP64ClightContext.context
            scalar.boxingType)
      (arguments_eq :
        arguments = [scalar.targetValue])
      (trace_eq :
        trace = base.emptyTrace)
      (result_eq :
        result = .pointer memory.nextBlock Offset.zero)
      (transition :
        BoxedScalarAllocationMemory memory finalMemory scalar) :
      Call base external arguments memory trace result finalMemory

/-- Extend a runtime interface with exact specialized scalar-boxing calls. -/
def extend
    (base : Runtime.Interface) :
    Runtime.Interface :=
  externalUnion base (Call base)

/-- Nonallocating call for `lean_box_uint32`. -/
theorem uint32_external
    {base : Runtime.Interface}
    {memory : Memory.State}
    (value : UInt32) :
    (extend base).externalCall
      (_root_.CertiLean.EmitC.ScalarBoxing.boxExternal
        LP64ClightContext.context .uint32)
      [.int value] memory base.emptyTrace
      (.long (taggedWord value.toNat)) memory :=
  externalCall_externalUnion_right
    (.uint32 rfl rfl rfl rfl rfl)

/-- Allocating call for any of the four heap-boxing helpers. -/
theorem allocating_external
    {base : Runtime.Interface}
    {memory finalMemory : Memory.State}
    (scalar : AllocatingBoxedScalar)
    (transition :
      BoxedScalarAllocationMemory memory finalMemory scalar) :
    (extend base).externalCall
      (_root_.CertiLean.EmitC.ScalarBoxing.boxExternal
        LP64ClightContext.context
        scalar.boxingType)
      [scalar.targetValue] memory base.emptyTrace
      (.pointer memory.nextBlock Offset.zero) finalMemory :=
  externalCall_externalUnion_right
    (.allocating rfl rfl rfl rfl transition)

end CertiLean.CompCert.V318.Concrete.Runtime.ScalarBoxingRuntimeLayer

/-!
## Exact size arguments from string lowering

Successful lowering has already emitted both string-size operands
as nonnegative C integer literals. On the pinned LP64 target, that success
proves that the UTF-8 byte count and logical character count both lie below
`2^63`, so their Clight casts are the exact unsigned 64-bit words required by
the concrete string runtime rule.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean.Compiler.LCNF
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

namespace Simulation.StringLiteralLowering

section ByteFit

variable
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {value : String}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState value}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    (compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)

include runtimeHeader directContext loweringState declaration destination value registration fresh
    header compatibility

/-- The emitted UTF-8 byte count fits the signed LP64 literal domain. -/
theorem byteFit
    (lowering :
      StringLiteralLowering
        header destination value registration fresh) :
    value.utf8ByteSize < 2 ^ 63 :=
  emittedNatLiteralSupported_lp64_lt
    LP64ClightContext.context value.utf8ByteSize rfl
    (emittedNatLiteralSupported_of_emission compatibility
      value.utf8ByteSize lowering.byteExpression lowering.byteEmission)

/-- The emitted logical character count fits the signed LP64 literal domain. -/
theorem lengthFit
    (lowering :
      StringLiteralLowering
        header destination value registration fresh) :
    value.length < 2 ^ 63 :=
  emittedNatLiteralSupported_lp64_lt
    LP64ClightContext.context value.length rfl
    (emittedNatLiteralSupported_of_emission compatibility
      value.length lowering.lengthExpression lowering.lengthEmission)

end ByteFit

end Simulation.StringLiteralLowering

namespace LiteralCallExecution.StringArgumentExecution

/--
Recover both exact runtime size words directly from the checked
lowering and the concrete execution of its generated argument list.
-/
theorem valuesOfLowering
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {runtimeHeader : Program.HeaderBoundary}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {declaration : LetDecl .impure}
    {destination :
      LetLocal directContext LP64ClightContext.context
        loweringState declaration}
    {value : String}
    {registration :
      LiteralStringLowering.Registration LP64ClightContext.context
        loweringState value}
    {fresh :
      ToClight.FreshTemporaryCertificate LP64ClightContext.context
        registration.finalState
        (RuntimeHeaderClight.objectPointerType
          LP64ClightContext.context)}
    {header :
      LiteralHeaderClight.ExternalBoundaryCertificate
        LP64ClightContext.context runtimeHeader}
    {locals :
      ClightSemantics.LocalEnvironment
        (clightModel program runtime)}
    {temps :
      ClightSemantics.TempEnvironment
        (clightModel program runtime)}
    {memory : Memory.State}
    (compatibility :
      NatLiteralTargetCompatibility directContext
        LP64ClightContext.context)
    (lowering :
      StringLiteralLowering
        header destination value registration fresh)
    (argument :
      LiteralCallExecution.StringArgumentExecution
        (clightModel program runtime)
        LP64ClightContext.context locals temps memory value
        registration.identifier) :
    StringArgumentValues value argument.byteValue argument.lengthValue :=
  values argument
    (Simulation.StringLiteralLowering.byteFit
      compatibility lowering)
    (Simulation.StringLiteralLowering.lengthFit
      compatibility lowering)

end LiteralCallExecution.StringArgumentExecution

end CertiLean.CompCert.V318.Concrete.Runtime
