/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Runtime.ReturnsAt
import LeanCodegen.Simulation.Concrete.Call.Header
import LeanCodegen.Simulation.Concrete.InternalRun
import LeanCodegen.CompCert.V318.Semantics.Unrebase

/-!
# `lean_unsigned_to_nat`, `lean_uintN_to_nat` and `lean_usize_to_nat` at every runtime interface

The emitter writes a `Nat` literal `n` below `UInt32.size` as the call `lean_unsigned_to_nat(n)`
(`EmitC.Direct`, as Lean's `emitNumLit`), and every larger literal through `lean_cstr_to_nat`.
In the assembled program, `lean_unsigned_to_nat` is the header's internal function
`Clight1.LiteralHeader.unsignedToNatFunction`, which calls the internal `lean_usize_to_nat`
(`Clight1.LiteralHeader.usizeToNatFunction`); its small branch (`n <= LEAN_MAX_SMALL_NAT`) calls the
internal `lean_box`, and its large branch calls the external `lean_big_usize_to_nat`.

`ReturnsInternally program runtime function arguments value initialMemory`: the call of the internal
`function` on `arguments` with the continuation `stop` has an internal execution (`InternalSteps`:
no state on it calls an external function or executes a builtin) with empty traces that returns
`value` to `stop`, in a memory that keeps every block of `initialMemory`; and every finite execution
from that call stops on it or passes its end (`InternalSteps.follows`).
`ReturnsInternally.of_callReturn` gives it from a run at the silent runtime
(`Runtime.Interface.silent`) to a caller frame over `stop`, moved by `InternalSteps.ofSilent`.

- `wideToNat_internalSteps`: for every certified program, every runtime interface, every function
  `big`, every word `n` with `n.toNat < smallNatBound lean64` (`2 ^ 63`, so
  `n <= LEAN_MAX_SMALL_NAT`) and every memory, `wideToNatFunction` (the form of
  `lean_usize_to_nat` whose large branch calls `big`) returns `.long (taggedWord n.toNat)`
  (`lean_box(n)`) on `n` internally. The premise is the small branch; above it the call reaches
  `big`, which this module does not model. The run is `usizeSmallExecution_of_lt`
  (`Simulation.Concrete.Inline`), the tagged branch of `lean_usize_to_nat` for every such word
  (`smallNat_compare_of_lt` selects it and `boxTaggedWord_eq_taggedWord`, `lean_box` of every word
  `n` is the tagged word of `n.toNat`, computes its result), moved to `big` by
  `USizeSmallExecution.withBig`, since the tagged branch does not reach the large one. Its instance
  is `lean_usize_to_nat(n)`, at `lean_big_usize_to_nat`.
- `uint64ToNat_internalSteps`: the same for the body of `lean_uint64_to_nat` of the lowered file
  (lean.h:1644, the body of `lean_usize_to_nat` with `uint64_t` for `size_t`, one type on LP64, and
  its own temporaries and `lean_big_uint64_to_nat`, `uint64ToNatIds`): the tagged branch of
  `usizeSmallExecution_of_lt_temporaries` at those identifiers.
- `toNat_internalSteps_of_shape`: the same for every function `temporary = lean_usize_to_nat(a);
  return temporary;` of one unsigned parameter `a` of an integer size `size` (read as it is or under
  an explicit cast to `size_t`), on every `UInt32` value canonical for that size. Its premises are
  the shape of the function (parameters, no local variables, the result type, the body) and that the
  parameter does not shadow the header's `lean_usize_to_nat`; there is no additional small-Nat-bound
  premise on the value, since the zero-extended value is below `2 ^ 32`. So the external
  `lean_big_usize_to_nat` is not reached at any runtime interface: the proof needs neither a closure
  of the external calls nor a dispatcher. Its instances are `literalUnsignedToNat_internalSteps`
  (the header's `lean_unsigned_to_nat`, `lean.h:1641`, at `.i32`) and `uintToNat_internalSteps` (the
  table bodies `UIntHeaderClight.toNatFunction` of `lean_uint8_to_nat`, `lean_uint16_to_nat` and
  `lean_uint32_to_nat`, `lean.h:2157`, `:2195`, `:2232`, at `.i8`, `.i16`, `.i32`, over every
  injective naming of their C names under which `lean_usize_to_nat` names the header's function and
  `lean_object` the LP64 structure).

For the call route of a body: `ReturnsInternally.computes` turns an internal return from every
memory into `Computes` (from every continuation, `Steps.rebase_returning`), which gives
`wideToNat_computes` (with its instance `usizeToNat_computes`), `uint64ToNat_computes`,
`literalUnsignedToNat_computes` and `uintToNat_computes`;
`clightCallRun_tagged` turns, for every scalar kind, a call that `Computes` the tagged word of
`payload < smallNatBound lean64` on the Clight value of a word into the `ClightCallRun` of the
source call with the result `.tagged payload` (`ClightCallRun.of_computes`,
`ValueRelation.tagged`).

For the calls of a module: `usizeToNatFunctions` maps `USize.toNat` and `USize.toBitVec` (the
constants with the C function `lean_usize_to_nat`, `Source.canonical`) to `lean_usize_to_nat` over
the LP64 identifiers, the function of every literal header (`usizeToNatFunction_eq`,
`usizeToNatFunctions_eq`), and `callsRefine_usizeToNat` gives, at every runtime interface, the
`CallsRefine` of the modeled externs over that map: a source step of either constant is
`Source.Model.Prim.usizeToNat` on a word `n` with `n.toNat < smallNatBound lean64`, the premise of
the step, so a call of a larger word has no source step and every claim over source runs is silent
about `USize.toNat` of a word of `2 ^ 63` or more (the large branch). Likewise
`uint64ToNatFunctions` maps `UInt64.toNat` and `UInt64.toBitVec` to the table body of
`lean_uint64_to_nat` (`UIntHeaderClight.uint64ToNatFunction`), the form of `lean_usize_to_nat`
over the LP64 identifiers with the temporaries of `lean_uint64_to_nat` and its
`lean_big_uint64_to_nat` (`uint64ToNatIds`, `uint64ToNatFunctions_eq`), and
`callsRefine_uint64ToNat` gives
its `CallsRefine` at every runtime interface, silent about a word of `2 ^ 63` or more
(`Source.Model.Prim.uint64ToNat`). `uintToNatFunctions ident`
maps `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat` and their aliases `toBitVec` to the table bodies
at the sizes of their kinds (`narrowToNatKind?`, `narrowSize`), and `callsRefine_uintToNat` gives
their `CallsRefine` at every runtime interface, for the three widths at once and for every word: a
source step of a conversion is `Source.Model.Prim.uintToNat`, which has no additional
small-Nat-bound premise on the word, and `uintToNat_computes_word` computes its result.
-/

namespace LeanCodegen.CompCert.V318.ClightSemantics

/-- An internal execution (`InternalSteps`) is an execution (`Steps`) with the same traces. -/
theorem InternalSteps.toSteps {model : Model} {functionEntry : FunctionEntry model}
    {source target : State model} {traces : List model.Trace}
    (internal : InternalSteps model functionEntry source traces target) :
    Steps model functionEntry source traces target := by
  induction internal with
  | refl state => exact .refl state
  | cons _ hstep _ ih => exact .cons hstep ih

end LeanCodegen.CompCert.V318.ClightSemantics

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.EmitC

/-- **An internal call that returns `value` to `stop`.** The call of the internal `function` on
`arguments` with the continuation `stop` from `initialMemory` has an internal execution with traces
that are all `runtime.emptyTrace` to the state that returns `value` to `stop` in a memory
`finalMemory` that keeps every block of `initialMemory`, and every finite execution from that call
either reaches that state internally or passes it. -/
def ReturnsInternally (program : CheckedProgram) (runtime : Runtime.Interface)
    (function : Clight.Function) (arguments : List (clightModel program runtime).Value)
    (value : (clightModel program runtime).Value) (initialMemory : Memory.State) : Prop :=
  ∃ traces finalMemory,
    ClightSemantics.InternalSteps (clightModel program runtime)
        (Clight1FunctionEntry program runtime)
        (.calling (.internal function) arguments .stop initialMemory)
        traces (.returning value .stop finalMemory) ∧
      (∀ trace ∈ traces, trace = runtime.emptyTrace) ∧
      initialMemory.PreservesExistingBlocks finalMemory ∧
      ∀ other traces',
        ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.calling (.internal function) arguments .stop initialMemory)
            traces' other →
          (∃ rest, ClightSemantics.InternalSteps (clightModel program runtime)
              (Clight1FunctionEntry program runtime) other rest
              (.returning value .stop finalMemory)) ∨
            ∃ rest, ClightSemantics.Steps (clightModel program runtime)
              (Clight1FunctionEntry program runtime)
              (.returning value .stop finalMemory) rest other

/-- A run at the silent runtime of the call of `function` from a caller frame over `stop` with
empty environments, to the caller executing `skip` with `value` in its temporary and the memory
`finalMemory` that keeps every block of `initialMemory`, gives `ReturnsInternally` at `runtime`. -/
theorem ReturnsInternally.of_callReturn
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {function caller : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {value : (clightModel program runtime).Value} {initialMemory finalMemory : Memory.State}
    {temporary : Clight.Ident} {traces : List runtime.Trace}
    (steps :
      ClightSemantics.Steps (clightModel program runtime.silent)
        (Clight1FunctionEntry program runtime.silent)
        (.calling (.internal function) arguments
          (.call (some temporary) caller (ClightSemantics.emptyLocalEnvironment _)
            (ClightSemantics.emptyTempEnvironment _) .stop) initialMemory)
        traces
        (.executing caller .skip .stop (ClightSemantics.emptyLocalEnvironment _)
          ((ClightSemantics.emptyTempEnvironment _).set temporary value) finalMemory))
    (preserves : initialMemory.PreservesExistingBlocks finalMemory) :
    ReturnsInternally program runtime function arguments value initialMemory := by
  obtain ⟨_, returned⟩ := steps.returning_of_callReturn
  have internal := InternalSteps.ofSilent returned
  exact ⟨_, finalMemory, internal, internal.traces_empty, preserves,
    fun _ _ steps => internal.follows (stepFunctional program runtime) steps⟩

/-- **A call of `lean_usize_to_nat` on an unsigned parameter takes the small branch, for every
size.** For the program of a certificate and its literal header, at every runtime interface
`runtime`, for every internal `function` of one parameter `parameter` of the unsigned integer type
of size `size` (`parameters_eq`), no local variables (`variables_eq`) and the result type
`lean_object *` (`returnType_eq`), whose body is `temporary = lean_usize_to_nat(argument); return
temporary;` over the header's `lean_usize_to_nat` (`body_eq`), where `argument` is the parameter
read either as it is (converted to `size_t` by the call) or under an explicit cast to `size_t`
(`shape`), and where the parameter does not shadow the header's `lean_usize_to_nat`
(`callee_ne`): for every `UInt32` value `value` canonical for the unsigned type of that size
(`canonical`: `Word32.cast size .unsigned value = value`, the zero-extended value of a word of that
size) and every memory, the call of `function` on `.int value` returns
`.long (taggedWord value.toNat)` internally (`ReturnsInternally`). These are all the premises; there
is no additional small-Nat-bound premise on the value: the conversion to `size_t` zero-extends it
(`widenedUInt32`) below `2 ^ 32 < smallNatBound lean64`, so the run is the tagged branch of
`lean_usize_to_nat` (`usizeSmallExecution_nonempty`) and the external `lean_big_usize_to_nat` is not
reached. Its instances are the header's `lean_unsigned_to_nat`
(`literalUnsignedToNat_internalSteps`) and the table bodies of `lean_uint8_to_nat`,
`lean_uint16_to_nat` and `lean_uint32_to_nat` (`uintToNat_internalSteps`). -/
theorem toNat_internalSteps_of_shape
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    {function : Clight.Function} {parameter temporary : Clight.Ident} {size : Clight.IntSize}
    {argument : Clight.Expr}
    (parameters_eq : function.parameters = [(parameter, .int size .unsigned Clight.noAttr)])
    (variables_eq : function.variables = [])
    (returnType_eq :
      function.returnType = LiteralInlineClight.objectPointerType LP64ClightContext.context)
    (body_eq :
      function.body =
        .sequence
          (.call (some temporary)
            (LiteralInlineClight.usizeToNatFunctionExpression LP64ClightContext.context
              header.literalIds) [argument])
          (.return (some (.tempVariable temporary
            (LiteralInlineClight.objectPointerType LP64ClightContext.context)))))
    (shape :
      argument = .variable parameter (.int size .unsigned Clight.noAttr) ∨
        argument =
          .cast (.variable parameter (.int size .unsigned Clight.noAttr))
            (LiteralInlineClight.sizeType LP64ClightContext.context))
    (callee_ne : header.literalIds.usizeToNat ≠ parameter)
    {value : UInt32}
    (canonical : Word32.cast size .unsigned value = value)
    (initialMemory : Memory.State) :
    ReturnsInternally program runtime function [.int value] (.long (taggedWord value.toNat))
      initialMemory := by
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    functionEntry_nonempty program runtime.silent function [.int value] initialMemory
      (by simp [parameters_eq, variables_eq])
      (by
        intro parameter member
        rw [parameters_eq, List.mem_singleton] at member
        subst parameter
        exact .int _ _ _)
      (by simp [parameters_eq])
  obtain ⟨read⟩ :=
    singletonParameterRead_nonempty entry parameters_eq
      ((byValueAssignment program runtime.silent).byValueReadback (.int _ _ _)
        (fun _ => Scalar.cast_canonical (Memory.scalarContext program.composites)
          (show Scalar.CanonicalFor (.int size .unsigned Clight.noAttr) (.int value) from
            canonical)))
  have usizeAbsent : locals header.literalIds.usizeToNat = none := by
    apply entry.localAbsent
    simp [parameters_eq, variables_eq, callee_ne]
  have arguments :
      ClightSemantics.EvalExprList (clightModel program runtime.silent) locals temps
        entryMemory [argument] [LiteralInlineClight.sizeType LP64ClightContext.context]
        [.long (widenedUInt32 value)] := by
    rcases shape with rfl | rfl
    · exact .cons read.evaluation (by cases size <;> rfl) .nil
    · exact .cons (.cast read.evaluation (by cases size <;> rfl)) (by rfl) .nil
  let target :=
    Clight1.LiteralResolution.resolvedUSizeTarget (temps := temps)
      certified header
      (by
        rw [← checkedProgramInput]
        exact globalEnvironment program runtime.silent entryMemory)
      (functionClassification program runtime.silent) usizeAbsent
  obtain ⟨_, calleeMemory, ⟨smallExecution⟩, calleePreservation⟩ :=
    usizeSmallExecution_nonempty certified program runtime.silent
      checkedProgramInput header value entryMemory
  let callee :=
    Clight1.LiteralExecution.USizeCalleeExecution.ofSmall smallExecution
      (IdentifierFacts.parameter_ne_firstCallTemporary header)
      (IdentifierFacts.parameter_ne_secondCallTemporary header)
      function locals temps temporary
  obtain ⟨finalMemory, ⟨execution⟩, preservation⟩ :=
    executionWithCleanup program runtime.silent entry calleePreservation
      (fun finalMemory =>
        Clight1.InternalExecution.CallReturnExecution (clightModel program runtime.silent)
          (Clight1FunctionEntry program runtime.silent)
          function
          (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
            header.initializationIds header.literalIds)
          [.int value] [.long (widenedUInt32 value)]
          (.long (taggedWord value.toNat)) (.long (taggedWord value.toNat))
          temporary
          (LiteralInlineClight.usizeToNatFunctionExpression LP64ClightContext.context
            header.literalIds)
          [argument]
          [LiteralInlineClight.sizeType LP64ClightContext.context]
          (LiteralInlineClight.objectPointerType LP64ClightContext.context)
          (.tempVariable temporary
            (LiteralInlineClight.objectPointerType LP64ClightContext.context))
          initialMemory entryMemory calleeMemory finalMemory)
      (fun _ freeLocals => {
        locals
        temps
        entry
        classify := target.classify
        functionValue := target.functionValue
        evaluateFunction := target.evaluateFunction
        evaluateArguments := arguments
        findFunction := target.findFunction
        functionType := by
          simpa [LiteralInlineClight.usizeToNatFunctionType] using
            Clight1.LiteralHeader.usizeToNatFunction_type LP64ClightContext.context
              header.initializationIds header.literalIds
        calleeTraces := callee.traces
        executeCallee := callee.steps
        returnExpressionValue := .long (taggedWord value.toNat)
        returnEvaluation := .temp (by simp [ClightSemantics.TempEnvironment.set])
        returnCast := by rw [returnType_eq]; rfl
        freeLocals })
  exact .of_callReturn
    (execution.steps body_eq function temporary
      (ClightSemantics.emptyLocalEnvironment _) (ClightSemantics.emptyTempEnvironment _)
      .stop) preservation

/-- **`lean_unsigned_to_nat` takes the small branch at every runtime interface.** For the program
of a certificate and its literal header, at every runtime interface, for every `UInt32` value
`value` and every memory, the call of the header's `lean_unsigned_to_nat`
(`Clight1.LiteralHeader.unsignedToNatFunction`) on `.int value` returns
`.long (taggedWord value.toNat)` internally: `toNat_internalSteps_of_shape` at the size `.i32`,
where every value is canonical. There is no additional small-Nat-bound premise on the value. -/
theorem literalUnsignedToNat_internalSteps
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface) (value : UInt32) (initialMemory : Memory.State) :
    ReturnsInternally program runtime
      (Clight1.LiteralHeader.unsignedToNatFunction LP64ClightContext.context header.literalIds)
      [.int value] (.long (taggedWord value.toNat)) initialMemory :=
  toNat_internalSteps_of_shape (size := .i32)
    (function :=
      Clight1.LiteralHeader.unsignedToNatFunction LP64ClightContext.context header.literalIds)
    (parameter := header.literalIds.parameter) (temporary := header.literalIds.firstCallTemporary)
    certified program checkedProgramInput header runtime rfl rfl rfl
    (by
      simp [Clight1.LiteralHeader.unsignedToNatFunction,
        LiteralInlineClight.unsignedToNatFunction, Clight1.RestoreLiftedBindings.function,
        Clight1.RestoreLiftedBindings.statement, Clight1.RestoreLiftedBindings.expression,
        Clight1.RestoreLiftedBindings.bindingType?,
        LiteralInlineClight.usizeToNatFunctionExpression,
        IdentifierFacts.parameter_ne_firstCallTemporary header]
      try rfl)
    (.inl rfl) (IdentifierFacts.usizeToNatIdentifier_ne_parameter header) rfl initialMemory

/-- The LP64 identifier of the C name `lean_usize_to_nat` is the identifier of the header's
`lean_usize_to_nat` (`Clight1.LiteralRuntimeHeader.BoundaryCertificate.usizeToNatIdentifier_eq`):
the premise `callee` of `uintToNat_internalSteps` at the naming
`LP64ClightContext.sourceIdentifier` that certify supplies. -/
theorem sourceIdentifier_usizeToNat {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader) :
    LP64ClightContext.sourceIdentifier "lean_usize_to_nat" = header.literalIds.usizeToNat := by
  have resolved := header.usizeToNatIdentifier_eq
  change
    some (LP64ClightContext.sourceIdentifier LiteralInlineClight.usizeToNatName) =
      some header.literalIds.usizeToNat at resolved
  exact Option.some.inj resolved

/-- **`lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat` take the small branch at
every runtime interface, for every size.** For the program of a certificate and its literal
header, at every runtime interface, for every injective naming `ident` of the C names
(`injective`) under which `lean_usize_to_nat` names the header's `lean_usize_to_nat` (`callee`)
and `lean_object` names the LP64 structure `lean_object` (`object`), for every integer size `size`,
every `UInt32` value canonical for the unsigned type of that size (`canonical`) and every memory,
the call of the table body `UIntHeaderClight.toNatFunction size ident`
(`return lean_usize_to_nat((size_t)a);`, `lean.h:2157`, `:2195`, `:2232` at `.i8`, `.i16`, `.i32`)
on `.int value` returns `.long (taggedWord value.toNat)` internally. These are all the premises;
there is no additional small-Nat-bound premise on the value (`toNat_internalSteps_of_shape`, with
the explicit cast). certify supplies `LP64ClightContext.sourceIdentifier`, whose premises are
`LP64ClightContext.sourceIdentifier_injective`, `sourceIdentifier_usizeToNat` and `rfl`. -/
theorem uintToNat_internalSteps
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    {ident : String → Clight.Ident} (injective : Function.Injective ident)
    (callee : ident "lean_usize_to_nat" = header.literalIds.usizeToNat)
    (object : ident "lean_object" = LP64ClightContext.sourceIdentifier "lean_object")
    (size : Clight.IntSize) {value : UInt32}
    (canonical : Word32.cast size .unsigned value = value)
    (initialMemory : Memory.State) :
    ReturnsInternally program runtime (UIntHeaderClight.toNatFunction size ident)
      [.int value] (.long (taggedWord value.toNat)) initialMemory :=
  toNat_internalSteps_of_shape (function := UIntHeaderClight.toNatFunction size ident)
    (parameter := ident "a") (temporary := ident UIntHeaderClight.temporaryName)
    certified program checkedProgramInput header runtime rfl rfl
    (by
      show UIntHeaderClight.objectPointer (ident "lean_object") = _
      rw [object]
      rfl)
    (by
      simp only [UIntHeaderClight.toNatFunction, UIntHeaderClight.toNat, object, callee]
      try rfl)
    (.inr rfl)
    (by rw [← callee]; exact fun same => absurd (injective same) (by decide))
    canonical initialMemory

/-- **The Clight function of a header conversion of a 64-bit word to `Nat`.** The form
`Clight1.LiteralHeader.usizeToNatFunction` of `lean_usize_to_nat` at the LP64 context over the
identifiers `initializationIds` and `ids`, with its large branch calling the function `big`: at
`ids.bigUSizeToNat` (`lean_big_usize_to_nat`) it is `lean_usize_to_nat` (lean.h:1635). The body
of `lean_uint64_to_nat` (lean.h:1644) is the same form with its own temporaries too
(`uint64ToNatIds`, `uint64ToNatFunctions_eq`). -/
def wideToNatFunction (initializationIds : InitializationHeaderClight.Identifiers)
    (ids : LiteralInlineClight.Identifiers) (big : Clight.Ident) : Clight.Function :=
  Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context initializationIds
    { ids with bigUSizeToNat := big }

/-- **The tagged branch of `lean_usize_to_nat` does not reach its large branch.** An execution
of the tagged branch of `lean_usize_to_nat` over the identifiers `ids` at the concrete function
entry (`USizeSmallExecution`) is one, with the same values and memories, of the function whose
large branch calls any other function `big`: the function entry reads only the parameters, the
local variables and the temporaries of the function, and the condition only its parameter, which
`big` does not change. -/
def _root_.LeanCodegen.EmitC.Clight1.LiteralExecution.USizeSmallExecution.withBig
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {initialization : InitializationHeaderClight.Identifiers}
    {ids : LiteralInlineClight.Identifiers}
    {argumentValue boxResultValue returnedValue : (clightModel program runtime).Value}
    {initialMemory boxMemory finalMemory : (clightModel program runtime).Memory}
    (execution :
      Clight1.LiteralExecution.USizeSmallExecution LP64ClightContext.context
        (clightModel program runtime) (Clight1FunctionEntry program runtime) initialization ids
        argumentValue boxResultValue returnedValue initialMemory boxMemory finalMemory)
    (big : Clight.Ident) :
    Clight1.LiteralExecution.USizeSmallExecution LP64ClightContext.context
      (clightModel program runtime) (Clight1FunctionEntry program runtime) initialization
      { ids with bigUSizeToNat := big }
      argumentValue boxResultValue returnedValue initialMemory boxMemory finalMemory where
  locals := execution.locals
  temps := execution.temps
  entryMemory := execution.entryMemory
  conditionValue := execution.conditionValue
  entry := by
    obtain ⟨allocatedMemory, namesNodup, allocation, parameters, temporaries⟩ := execution.entry
    exact ⟨allocatedMemory, namesNodup, allocation, parameters, temporaries⟩
  condition := {
    limitValue := execution.condition.limitValue
    parameter := execution.condition.parameter
    shift := execution.condition.shift
    compare := execution.condition.compare
    boolValue := execution.condition.boolValue }
  boxTarget := execution.boxTarget
  boxFunction_eq := execution.boxFunction_eq
  argumentCast := execution.argumentCast
  boxBody := execution.boxBody
  returnCast := execution.returnCast
  freeLocals := execution.freeLocals

/-- **An internal return from every memory computes.** When the call of `function` on `arguments`
returns `value` internally (`ReturnsInternally`) from every memory and `value` is not the undefined
value of the model, the call `Computes` `value`: from every continuation it runs to the return of
`value` to the call continuation (`Steps.rebase_returning`). -/
theorem ReturnsInternally.computes {program : CheckedProgram} {runtime : Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {value : (clightModel program runtime).Value}
    (returns : ∀ initialMemory,
      ReturnsInternally program runtime function arguments value initialMemory)
    (defined : value ≠ (clightModel program runtime).undefined) :
    LeanCodegen.Runtime.Header.Inline.Computes program runtime function arguments value := by
  intro initialMemory
  obtain ⟨traces, finalMemory, internal, -, preserves, -⟩ := returns initialMemory
  exact ⟨finalMemory, preserves, fun continuation =>
    ⟨traces, ClightSemantics.Steps.rebase_returning continuation (by exact trivial) defined
      internal.toSteps⟩⟩

/-- **A call that computes a tagged word is a Clight call run.** For every scalar kind `kind`, word
`w` and natural `payload < smallNatBound lean64`: when `function` on the Clight value of `w`
(`scalarValue kind w`) `Computes` `.long (taggedWord payload)`, the source call on
`.scalar (kind.scalar w)` from `state` back to `state` with the result `.tagged payload`, which
satisfies `resultTyped`, has a `ClightCallRun` of `function`; the returned word is related to
`.tagged payload` in every world (`ValueRelation.tagged`). -/
theorem clightCallRun_tagged {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : LeanCodegen.Runtime.Value → Prop} {state : LeanCodegen.Runtime.State}
    {kind : Source.ScalarKind} {w : kind.Word} {payload : Nat}
    (small : payload < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (computes :
      LeanCodegen.Runtime.Header.Inline.Computes program runtime function
        [Header.scalarValue kind w] (.long (taggedWord payload)))
    (typed : resultTyped (.tagged payload)) :
    ClightCallRun program runtime projectionIds function resultTyped
      [.scalar (kind.scalar w)] state state (.tagged payload) :=
  Header.ClightCallRun.of_computes (fun _ _ related => by
    rw [Header.argumentValues_of_words? (kinds := [kind]) (words := (w, ()))
      (by cases kind <;> rfl) related]
    exact ⟨_, computes, fun _ => ⟨.tagged _ small, trivial⟩⟩) typed

section WideToNat

variable {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  (certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main)
  (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
  (header :
    Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
  (runtime : Runtime.Interface)

include certified checkedProgramInput

/-- **The small branch of a 64-bit `to_nat` conversion at every runtime interface.** For the
program of a certificate and its literal header, at every runtime interface `runtime`, for every
function `big` of the large branch, every word `n` with `n.toNat < smallNatBound lean64`
(`n <= LEAN_MAX_SMALL_NAT`, the premise `small`) and every memory, the call of
`wideToNatFunction` over the identifiers of the header and `big` on `.long n` returns
`.long (taggedWord n.toNat)` internally (`ReturnsInternally`): the tagged branch of
`usizeSmallExecution_of_lt`, moved to `big` by `USizeSmallExecution.withBig`. The premise `small`
is the only one on the word: the theorem is silent about a word of `2 ^ 63` or more, whose call
reaches `big`. Its instance is `lean_usize_to_nat`, at its `lean_big_usize_to_nat`; the body of
`lean_uint64_to_nat`, whose temporaries differ too, is `uint64ToNat_internalSteps`. -/
theorem wideToNat_internalSteps
    (big : Clight.Ident)
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    ReturnsInternally program runtime
      (wideToNatFunction header.initializationIds header.literalIds big)
      [.long n] (.long (taggedWord n.toNat)) initialMemory := by
  obtain ⟨_, _, ⟨execution⟩, preserves⟩ :=
    usizeSmallExecution_of_lt certified program runtime.silent checkedProgramInput header small
      initialMemory
  exact .of_callReturn
    ((execution.withBig big).steps (IdentifierFacts.parameter_ne_firstCallTemporary header)
      (IdentifierFacts.parameter_ne_secondCallTemporary header)
      (wideToNatFunction header.initializationIds header.literalIds big)
      header.literalIds.firstCallTemporary
      (ClightSemantics.emptyLocalEnvironment _) (ClightSemantics.emptyTempEnvironment _)
      .stop) preserves

/-- **A 64-bit `to_nat` conversion computes `lean_box(n)` for every small word.** For the program
of a certificate and its literal header, at every runtime interface, for every function `big` of the
large branch and every word `n` with `n.toNat < smallNatBound lean64` (the premise `small`), the
call of `wideToNatFunction` over the identifiers of the header and `big` on `.long n` `Computes`
`.long (taggedWord n.toNat)` (`wideToNat_internalSteps`); it is silent about a word of `2 ^ 63` or
more. Its instance is `lean_usize_to_nat` (`usizeToNat_computes`); the body of
`lean_uint64_to_nat` is `uint64ToNat_computes`. -/
theorem wideToNat_computes
    (big : Clight.Ident)
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    LeanCodegen.Runtime.Header.Inline.Computes program runtime
      (wideToNatFunction header.initializationIds header.literalIds big)
      [.long n] (.long (taggedWord n.toNat)) :=
  ReturnsInternally.computes
    (wideToNat_internalSteps certified program checkedProgramInput header runtime big small)
    (by simp [clightModel])

/-- **`lean_usize_to_nat` computes `lean_box(n)` for every small word.** For the program of a
certificate and its literal header, at every runtime interface and for every `size_t` word `n` with
`n.toNat < smallNatBound lean64` (the premise `small`), the call of the header's
`lean_usize_to_nat` on `.long n` `Computes` `.long (taggedWord n.toNat)`: `wideToNat_computes` at
the header's `lean_big_usize_to_nat`. It is silent about a word of `2 ^ 63` or more. -/
theorem usizeToNat_computes
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    LeanCodegen.Runtime.Header.Inline.Computes program runtime
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds header.literalIds)
      [.long n] (.long (taggedWord n.toNat)) :=
  wideToNat_computes certified program checkedProgramInput header runtime
    header.literalIds.bigUSizeToNat small

end WideToNat

/-- **`lean_unsigned_to_nat` computes `lean_box(value)` for every value.** For the program of a
certificate and its literal header, at every runtime interface and for every `UInt32` value
`value`, the call of the header's `lean_unsigned_to_nat` on `.int value` `Computes`
`.long (taggedWord value.toNat)` (`literalUnsignedToNat_internalSteps`). There is no additional
small-Nat-bound premise on the value. -/
theorem literalUnsignedToNat_computes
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface) (value : UInt32) :
    LeanCodegen.Runtime.Header.Inline.Computes program runtime
      (Clight1.LiteralHeader.unsignedToNatFunction LP64ClightContext.context header.literalIds)
      [.int value] (.long (taggedWord value.toNat)) :=
  ReturnsInternally.computes
    (literalUnsignedToNat_internalSteps certified program checkedProgramInput header runtime value)
    (by simp [clightModel])

/-- **`lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat` compute `lean_box(value)`
for every size.** For the program of a certificate and its literal header, at every runtime
interface, for every injective naming `ident` of the C names under which `lean_usize_to_nat` names
the header's `lean_usize_to_nat` (`callee`) and `lean_object` the LP64 structure `lean_object`
(`object`), for every integer size `size` and every `UInt32` value canonical for the unsigned type
of that size (`canonical`), the call of the table body `UIntHeaderClight.toNatFunction size ident`
on `.int value` `Computes` `.long (taggedWord value.toNat)` (`uintToNat_internalSteps`); these are
all the premises, with no additional small-Nat-bound premise. At `.i8`, `.i16` and `.i32` with the
value `.int w.toUInt32` (`Header.scalarValue` of a `UInt8`, `UInt16` or `UInt32` word, whose
canonical laws are `Inline.UIntWidth.uint8.canonical`, …) these are `lean_uint8_to_nat`,
`lean_uint16_to_nat` and `lean_uint32_to_nat` (`uintToNat_computes_word`). -/
theorem uintToNat_computes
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    {ident : String → Clight.Ident} (injective : Function.Injective ident)
    (callee : ident "lean_usize_to_nat" = header.literalIds.usizeToNat)
    (object : ident "lean_object" = LP64ClightContext.sourceIdentifier "lean_object")
    (size : Clight.IntSize) {value : UInt32}
    (canonical : Word32.cast size .unsigned value = value) :
    LeanCodegen.Runtime.Header.Inline.Computes program runtime
      (UIntHeaderClight.toNatFunction size ident)
      [.int value] (.long (taggedWord value.toNat)) :=
  ReturnsInternally.computes
    (uintToNat_internalSteps certified program checkedProgramInput header runtime injective
      callee object size canonical)
    (by simp [clightModel])

/-- **`lean_usize_to_nat` with a large branch is the same over every certified identifiers.**
Over every two initialization slices and literal slices of identifiers of a context that resolve
their C names (`InitializationIdentifierCertificate`, `LiteralInlineClight.IdentifierCertificate`)
and every two equal identifiers `big₁ = big₂` of the function of the large branch, the Clight1 body
of `lean_usize_to_nat` (`Clight1.LiteralHeader.usizeToNatFunction`) over the first slices with its
large branch calling `big₁` is the one over the second slices calling `big₂`: it names only the
context's identifiers of `lean_box` and `n`, the function of its large branch and its fresh
identifiers `0` and `1`. -/
theorem usizeToNatFunction_withBig_eq
    {context : ToClight.Context}
    {initialization₁ initialization₂ : InitializationHeaderClight.Identifiers}
    {ids₁ ids₂ : LiteralInlineClight.Identifiers}
    (initialized₁ :
      Clight1.RuntimeHeader.InitializationIdentifierCertificate context initialization₁)
    (initialized₂ :
      Clight1.RuntimeHeader.InitializationIdentifierCertificate context initialization₂)
    (identified₁ : LiteralInlineClight.IdentifierCertificate context ids₁)
    (identified₂ : LiteralInlineClight.IdentifierCertificate context ids₂)
    {big₁ big₂ : Clight.Ident} (big : big₁ = big₂) :
    Clight1.LiteralHeader.usizeToNatFunction context initialization₁
        { ids₁ with bigUSizeToNat := big₁ } =
      Clight1.LiteralHeader.usizeToNatFunction context initialization₂
        { ids₂ with bigUSizeToNat := big₂ } := by
  have box : initialization₁.box = initialization₂.box :=
    Option.some.inj (initialized₁.boxIdentifier_eq.symm.trans initialized₂.boxIdentifier_eq)
  have parameter : ids₁.parameter = ids₂.parameter :=
    Option.some.inj
      (identified₁.parameterIdentifier_eq.symm.trans identified₂.parameterIdentifier_eq)
  have first : ids₁.firstCallTemporary = ids₂.firstCallTemporary :=
    Option.some.inj (identified₁.firstCallTemporaryIdentifier_eq.symm.trans
      identified₂.firstCallTemporaryIdentifier_eq)
  have second : ids₁.secondCallTemporary = ids₂.secondCallTemporary :=
    Option.some.inj (identified₁.secondCallTemporaryIdentifier_eq.symm.trans
      identified₂.secondCallTemporaryIdentifier_eq)
  simp only [Clight1.LiteralHeader.usizeToNatFunction, LiteralInlineClight.usizeToNatFunction,
    LiteralInlineClight.smallNatCondition, LiteralInlineClight.usizeToNatSmallBranch,
    LiteralInlineClight.usizeToNatLargeBranch, LiteralInlineClight.boxFunctionExpression,
    LiteralInlineClight.bigUSizeToNatFunctionExpression, box, parameter, big, first, second]

/-- **`lean_usize_to_nat` is the same over every certified identifiers.** Over every two
initialization slices and literal slices of identifiers of a context that resolve their C names,
the Clight1 body of `lean_usize_to_nat` is the same: `usizeToNatFunction_withBig_eq` at the
identifiers of `lean_big_usize_to_nat` of the two literal slices, which are equal. -/
theorem usizeToNatFunction_eq
    {context : ToClight.Context}
    {initialization₁ initialization₂ : InitializationHeaderClight.Identifiers}
    {ids₁ ids₂ : LiteralInlineClight.Identifiers}
    (initialized₁ :
      Clight1.RuntimeHeader.InitializationIdentifierCertificate context initialization₁)
    (initialized₂ :
      Clight1.RuntimeHeader.InitializationIdentifierCertificate context initialization₂)
    (identified₁ : LiteralInlineClight.IdentifierCertificate context ids₁)
    (identified₂ : LiteralInlineClight.IdentifierCertificate context ids₂) :
    Clight1.LiteralHeader.usizeToNatFunction context initialization₁ ids₁ =
      Clight1.LiteralHeader.usizeToNatFunction context initialization₂ ids₂ := by
  have general := usizeToNatFunction_withBig_eq initialized₁ initialized₂ identified₁ identified₂
    (Option.some.inj
      (identified₁.bigUSizeToNatIdentifier_eq.symm.trans identified₂.bigUSizeToNatIdentifier_eq))
  exact general

/-- The Clight functions of the calls of `USize.toNat`: `lean_usize_to_nat`
(`Clight1.LiteralHeader.usizeToNatFunction`) over the LP64 identifiers of the initialization and
literal slices (`RuntimeHeaderClight.identifiers`, `LiteralInlineClight.identifiers`) at every
name whose canonical name is `USize.toNat` (`USize.toNat` and `USize.toBitVec`,
`Source.canonical`), `none` at every other name. It is the function of the literal header of every
certificate (`usizeToNatFunctions_eq`), and a closed term that the kernel evaluates. -/
def usizeToNatFunctions (name : Lean.Name) : Option Clight.Function :=
  if Source.canonical name = ``USize.toNat then
    match RuntimeHeaderClight.identifiers LP64ClightContext.context,
        LiteralInlineClight.identifiers LP64ClightContext.context with
    | .ok initialization, .ok ids =>
        some (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
          initialization ids)
    | _, _ => none
  else none

/-- A name that `usizeToNatFunctions` maps has the canonical name `USize.toNat`. -/
theorem canonical_of_usizeToNatFunctions {name : Lean.Name} {function : Clight.Function}
    (found : usizeToNatFunctions name = some function) :
    Source.canonical name = ``USize.toNat := by
  unfold usizeToNatFunctions at found
  split at found
  · assumption
  · cases found

/-- **`usizeToNatFunctions` is the `lean_usize_to_nat` of every literal header.** For every literal
header `header` of the LP64 context, `usizeToNatFunctions` maps every name whose canonical name is
`USize.toNat` to the header's `lean_usize_to_nat` (`usizeToNatFunction_eq` at the identifiers of
the header and the LP64 identifiers). -/
theorem usizeToNatFunctions_eq {runtimeHeader : Program.HeaderBoundary}
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {name : Lean.Name} (named : Source.canonical name = ``USize.toNat) :
    usizeToNatFunctions name =
      some (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds header.literalIds) := by
  obtain ⟨initialization, resolved⟩ :
      ∃ ids, RuntimeHeaderClight.identifiers LP64ClightContext.context = .ok ids := ⟨_, rfl⟩
  obtain ⟨ids, literal⟩ :
      ∃ ids, LiteralInlineClight.identifiers LP64ClightContext.context = .ok ids := ⟨_, rfl⟩
  rw [usizeToNatFunctions, ite_eq_left named, resolved, literal]
  exact congrArg some (usizeToNatFunction_eq
    (Clight1.RuntimeHeader.initializationIdentifierCertificate_of_identifiers _ _ resolved)
    header.inline.initializationIdentifiers
    (LiteralInlineClight.identifierCertificate_of_identifiers _ _ literal)
    header.inline.literalIdentifiers)

/-- **The calls of `USize.toNat` refine at every runtime interface.** For the program of a
certificate and its literal header, at every runtime interface and for every module `P` that
declares no constant with the C function of `USize.toNat` (`undeclared`), the modeled externs
(`Source.Model.prim`) refine (`CallsRefine`) over `usizeToNatFunctions`, the header's
`lean_usize_to_nat` (`usizeToNatFunctions_eq`): a call of `USize.toNat` or `USize.toBitVec` is the
step `Source.Model.Prim.usizeToNat` (`Prim.toCanonical`, `Prim.usizeToNat_inv`) on a word `n` with
`n.toNat < smallNatBound lean64`, the premise of the step; it keeps the state, and
`clightCallRun_tagged` at the kind `usize` from `usizeToNat_computes` is its `ClightCallRun`. The
premises are `undeclared` and those of the certificate. Since a call of a word of `2 ^ 63` or more
has no source step, the theorem, and every claim over source runs built on it, is silent about
such a call. -/
theorem callsRefine_usizeToNat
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``USize.toNat) :
    CallsRefine program runtime projectionIds P usizeToNatFunctions Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  have named := canonical_of_usizeToNatFunctions mapped
  rw [usizeToNatFunctions_eq header named] at mapped
  cases mapped
  have step := Source.Model.Prim.toCanonical call
  rw [named] at step
  obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.usizeToNat_inv step
  refine ⟨fun _ => rfl, clightCallRun_tagged (kind := .usize) small
    (usizeToNat_computes certified program checkedProgramInput header runtime small) ?_⟩
  rintro ⟨d, member, rfl⟩
  exact absurd named (undeclared d member)

/-- The Clight functions of the calls of `UInt64.toNat`: the body of `lean_uint64_to_nat`
(lean.h:1644) that the lowered file defines (`ToClight.headerBodies`), the table body
`UIntHeaderClight.uint64ToNatFunction` over the naming `LP64ClightContext.sourceIdentifier` of the
lowering, at every name whose canonical name is `UInt64.toNat` (`UInt64.toNat` and
`UInt64.toBitVec`, `Source.canonical`), `none` at every other name. It is the body of
`lean_usize_to_nat` over the identifiers of every literal header with the temporaries and the large
branch of `lean_uint64_to_nat` (`uint64ToNatFunctions_eq`), and a closed term that the kernel
evaluates. -/
def uint64ToNatFunctions (name : Lean.Name) : Option Clight.Function :=
  if Source.canonical name = ``UInt64.toNat then
    some (UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier)
  else none

/-- A name that `uint64ToNatFunctions` maps has the canonical name `UInt64.toNat`. -/
theorem canonical_of_uint64ToNatFunctions {name : Lean.Name} {function : Clight.Function}
    (found : uint64ToNatFunctions name = some function) :
    Source.canonical name = ``UInt64.toNat := by
  unfold uint64ToNatFunctions at found
  split at found
  · assumption
  · cases found

section UInt64ToNat

variable {runtimeHeader : Program.HeaderBoundary}
  (header :
    Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)

/-- The identifiers of the body of `lean_uint64_to_nat` of the lowered file over a literal header
`header`: those of `header` with the LP64 identifiers of the temporaries
`UIntHeaderClight.temporaryName` and `UIntHeaderClight.bigTemporaryName` of its calls and of the
function `lean_big_uint64_to_nat` of its large branch. -/
def uint64ToNatIds (ids : LiteralInlineClight.Identifiers) : LiteralInlineClight.Identifiers :=
  { ids with
    firstCallTemporary := LP64ClightContext.sourceIdentifier UIntHeaderClight.temporaryName
    secondCallTemporary := LP64ClightContext.sourceIdentifier UIntHeaderClight.bigTemporaryName
    bigUSizeToNat := LP64ClightContext.sourceIdentifier "lean_big_uint64_to_nat" }

/-- The parameter `n` of the body of `lean_uint64_to_nat` is neither of its temporaries. -/
theorem uint64ToNatIds_parameter_ne :
    (uint64ToNatIds header.literalIds).parameter ≠
        (uint64ToNatIds header.literalIds).firstCallTemporary ∧
      (uint64ToNatIds header.literalIds).parameter ≠
        (uint64ToNatIds header.literalIds).secondCallTemporary := by
  have parameter : header.literalIds.parameter = LP64ClightContext.sourceIdentifier "n" :=
    Option.some.inj (header.inline.literalIdentifiers.parameterIdentifier_eq.symm.trans rfl)
  simp only [uint64ToNatIds, parameter]
  exact ⟨fun same => absurd (LP64ClightContext.sourceIdentifier_injective same) (by decide),
    fun same => absurd (LP64ClightContext.sourceIdentifier_injective same) (by decide)⟩

/-- **`uint64ToNatFunctions` is `lean_usize_to_nat` with the names of `lean_uint64_to_nat`.** For
every literal header `header` of the LP64 context, `uint64ToNatFunctions` maps every name whose
canonical name is `UInt64.toNat` to the body of `lean_usize_to_nat`
(`Clight1.LiteralHeader.usizeToNatFunction`) over the identifiers of `header` with the
temporaries and the large branch of `lean_uint64_to_nat` (`uint64ToNatIds`): the header names
`lean_box` and `n` by their LP64 identifiers (`InitializationIdentifierCertificate`,
`LiteralInlineClight.IdentifierCertificate`), and `uint64_t` is `size_t` on LP64. -/
theorem uint64ToNatFunctions_eq {name : Lean.Name}
    (named : Source.canonical name = ``UInt64.toNat) :
    uint64ToNatFunctions name = some (Clight1.LiteralHeader.usizeToNatFunction
      LP64ClightContext.context header.initializationIds (uint64ToNatIds header.literalIds)) := by
  have box : header.initializationIds.box = LP64ClightContext.sourceIdentifier "lean_box" :=
    Option.some.inj (header.inline.initializationIdentifiers.boxIdentifier_eq.symm.trans rfl)
  have parameter : header.literalIds.parameter = LP64ClightContext.sourceIdentifier "n" :=
    Option.some.inj (header.inline.literalIdentifiers.parameterIdentifier_eq.symm.trans rfl)
  obtain ⟨first, second⟩ := uint64ToNatIds_parameter_ne header
  -- `RestoreLiftedBindings` is unfolded by the generic equations `rem` .. `sR` below, never by
  -- its definitions: a definition unfolding is a definitional step that the kernel checks again,
  -- and its check of the `.tempVariable` case decides `bindingType?` on the closed LP64
  -- identifiers (UTF-8 encodings of the temporary and parameter names), which the Rocq import
  -- evaluates
  have size :
      LiteralInlineClight.sizeType LP64ClightContext.context = ScalarClight.uint64Type := rfl
  have size' :
      InitializationHeaderClight.sizeType LP64ClightContext.context = ScalarClight.uint64Type := rfl
  have object : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      UIntHeaderClight.objectPointer (LP64ClightContext.sourceIdentifier "lean_object") := rfl
  have limit : LiteralInlineClight.smallNatLimitExpression LP64ClightContext.context =
      .binary .shiftRight (.constLong (UInt64.ofNat 18446744073709551615) ScalarClight.uint64Type)
        ScalarClight.one ScalarClight.uint64Type := rfl
  have rem : ∀ l : List Clight1.RestoreLiftedBindings.Binding,
      Clight1.RestoreLiftedBindings.remainingTemporaries [] l = l := fun l => by
    simp [Clight1.RestoreLiftedBindings.remainingTemporaries,
      Clight1.RestoreLiftedBindings.containsIdentifier]
  have eB : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) operation left right type,
      Clight1.RestoreLiftedBindings.expression bs (.binary operation left right type) =
        .binary operation (Clight1.RestoreLiftedBindings.expression bs left)
          (Clight1.RestoreLiftedBindings.expression bs right) type := fun _ _ _ _ _ => rfl
  have eV : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) name type,
      Clight1.RestoreLiftedBindings.expression bs (.variable name type) = .variable name type :=
    fun _ _ _ => rfl
  have eL : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) bits type,
      Clight1.RestoreLiftedBindings.expression bs (.constLong bits type) = .constLong bits type :=
    fun _ _ _ => rfl
  have eI : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) bits type,
      Clight1.RestoreLiftedBindings.expression bs (.constInt bits type) = .constInt bits type :=
    fun _ _ _ => rfl
  have eT : ∀ (bound : Clight.Ident) (boundType : Clight.CType) name type,
      Clight1.RestoreLiftedBindings.expression [(bound, boundType)] (.tempVariable name type) =
        if bound = name then .variable name boundType else .tempVariable name type := by
    intro bound boundType name type
    by_cases same : bound = name <;>
      simp [Clight1.RestoreLiftedBindings.expression, Clight1.RestoreLiftedBindings.bindingType?,
        same]
  have sI : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) condition thenBranch elseBranch,
      Clight1.RestoreLiftedBindings.statement bs (.ifThenElse condition thenBranch elseBranch) =
        .ifThenElse (Clight1.RestoreLiftedBindings.expression bs condition)
          (Clight1.RestoreLiftedBindings.statement bs thenBranch)
          (Clight1.RestoreLiftedBindings.statement bs elseBranch) := fun _ _ _ _ => rfl
  have sS : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) first second,
      Clight1.RestoreLiftedBindings.statement bs (.sequence first second) =
        .sequence (Clight1.RestoreLiftedBindings.statement bs first)
          (Clight1.RestoreLiftedBindings.statement bs second) := fun _ _ _ => rfl
  have sC : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) result function arguments,
      Clight1.RestoreLiftedBindings.statement bs (.call result function arguments) =
        .call result (Clight1.RestoreLiftedBindings.expression bs function)
          (arguments.map (Clight1.RestoreLiftedBindings.expression bs)) := fun _ _ _ _ => rfl
  have sR : ∀ (bs : List Clight1.RestoreLiftedBindings.Binding) value,
      Clight1.RestoreLiftedBindings.statement bs (.return value) =
        .return (value.map (Clight1.RestoreLiftedBindings.expression bs)) := fun _ _ => rfl
  rw [uint64ToNatFunctions, ite_eq_left named]
  simp only [uint64ToNatIds, parameter] at first second
  simp only [uint64ToNatIds, Clight1.LiteralHeader.usizeToNatFunction,
    LiteralInlineClight.usizeToNatFunction, LiteralInlineClight.smallNatCondition,
    LiteralInlineClight.usizeToNatSmallBranch, LiteralInlineClight.usizeToNatLargeBranch,
    LiteralInlineClight.boxFunctionExpression, LiteralInlineClight.bigUSizeToNatFunctionExpression,
    box, parameter, Clight1.RestoreLiftedBindings.function, rem, eB, eV, eL, eI, eT, sI, sS, sC, sR,
    first, second, ite_true, ite_false, List.map_cons, List.map_nil, Option.map_some,
    List.append_nil,
    UIntHeaderClight.uint64ToNatFunction, UIntHeaderClight.uint64ToNat, size, size', object, limit,
    ScalarClight.one, InitializationHeaderClight.boxFunctionType,
    LiteralInlineClight.usizeToNatFunctionType]

variable {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {main : Clight.Ident}
  (certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main)
  (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
  (runtime : Runtime.Interface)

include header certified checkedProgramInput

/-- **The small branch of `lean_uint64_to_nat` at every runtime interface.** For the program of a
certificate and a literal header `header`, at every runtime interface `runtime`, every word `n`
with `n.toNat < smallNatBound lean64` (`n <= LEAN_MAX_SMALL_NAT`, the premise `small`) and every
memory, the call of the body of `lean_uint64_to_nat` of the lowered file (`uint64ToNatFunctions_eq`)
on `.long n` returns `.long (taggedWord n.toNat)` internally (`ReturnsInternally`): the tagged
branch of `usizeSmallExecution_of_lt_temporaries` at its temporaries and large branch
(`uint64ToNatIds`), which are not its parameter (`uint64ToNatIds_parameter_ne`). It is silent about
a word of `2 ^ 63` or more, whose call reaches `lean_big_uint64_to_nat`. -/
theorem uint64ToNat_internalSteps
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64)
    (initialMemory : Memory.State) :
    ReturnsInternally program runtime
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds (uint64ToNatIds header.literalIds))
      [.long n] (.long (taggedWord n.toNat)) initialMemory := by
  obtain ⟨_, _, ⟨execution⟩, preserves⟩ :=
    usizeSmallExecution_of_lt_temporaries certified program runtime.silent checkedProgramInput
      header (uint64ToNatIds header.literalIds).firstCallTemporary
      (uint64ToNatIds header.literalIds).secondCallTemporary
      (uint64ToNatIds header.literalIds).bigUSizeToNat small initialMemory
  exact .of_callReturn
    (execution.steps (uint64ToNatIds_parameter_ne header).1
      (uint64ToNatIds_parameter_ne header).2
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds (uint64ToNatIds header.literalIds))
      (uint64ToNatIds header.literalIds).firstCallTemporary
      (ClightSemantics.emptyLocalEnvironment _) (ClightSemantics.emptyTempEnvironment _)
      .stop) preserves

/-- **`lean_uint64_to_nat` computes `lean_box(n)` for every small word.** For the program of a
certificate and a literal header `header`, at every runtime interface and for every word `n` with
`n.toNat < smallNatBound lean64` (the premise `small`), the call of the body of
`lean_uint64_to_nat` of the lowered file on `.long n` `Computes` `.long (taggedWord n.toNat)`
(`uint64ToNat_internalSteps`); it is silent about a word of `2 ^ 63` or more. -/
theorem uint64ToNat_computes
    {n : UInt64}
    (small : n.toNat < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64) :
    LeanCodegen.Runtime.Header.Inline.Computes program runtime
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds (uint64ToNatIds header.literalIds))
      [.long n] (.long (taggedWord n.toNat)) :=
  ReturnsInternally.computes
    (uint64ToNat_internalSteps header certified program checkedProgramInput runtime small)
    (by simp [clightModel])

/-- **The calls of `UInt64.toNat` refine at every runtime interface.** For the program of a
certificate and a literal header `header`, at every runtime interface and for every module `P` that
declares no constant with the C function of `UInt64.toNat` (`undeclared`), the modeled externs
(`Source.Model.prim`) refine (`CallsRefine`) over `uint64ToNatFunctions`
(`uint64ToNatFunctions_eq`): a call of `UInt64.toNat` or `UInt64.toBitVec` is the step
`Source.Model.Prim.uint64ToNat` (`Prim.toCanonical`, `Prim.uint64ToNat_inv`) on a word `n` with
`n.toNat < smallNatBound lean64`, the premise of the step; it keeps the state, and
`clightCallRun_tagged` at the kind `uint64` from `uint64ToNat_computes` is its `ClightCallRun`. The
premises are `undeclared` and those of the certificate. Since a call of a word of `2 ^ 63` or more
has no source step, the theorem, and every claim over source runs built on it, is silent about
such a call. -/
theorem callsRefine_uint64ToNat (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``UInt64.toNat) :
    CallsRefine program runtime projectionIds P uint64ToNatFunctions Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  have named := canonical_of_uint64ToNatFunctions mapped
  rw [uint64ToNatFunctions_eq header named] at mapped
  cases mapped
  have step := Source.Model.Prim.toCanonical call
  rw [named] at step
  obtain ⟨n, small, rfl, rfl, rfl⟩ := Source.Model.Prim.uint64ToNat_inv step
  refine ⟨fun _ => rfl, clightCallRun_tagged (kind := .uint64) small
    (uint64ToNat_computes header certified program checkedProgramInput runtime small) ?_⟩
  rintro ⟨d, member, rfl⟩
  exact absurd named (undeclared d member)

end UInt64ToNat

/-- The scalar kind of the conversion `UInt8.toNat`, `UInt16.toNat` or `UInt32.toNat` named
`name` (`Source.ScalarKind.narrowToNat?`), `none` at every other name. -/
def narrowToNatKind? : Lean.Name → Option Source.ScalarKind
  | ``UInt8.toNat => some .uint8
  | ``UInt16.toNat => some .uint16
  | ``UInt32.toNat => some .uint32
  | _ => none

/-- `narrowToNatKind?` is a left inverse of `Source.ScalarKind.narrowToNat?`. -/
theorem narrowToNat?_of_narrowToNatKind? {name : Lean.Name} {kind : Source.ScalarKind}
    (found : narrowToNatKind? name = some kind) : kind.narrowToNat? = some name := by
  unfold narrowToNatKind? at found
  split at found <;> cases found <;> rfl

/-- The integer size of the C type of the words of a scalar kind of at most 32 bits: `.i8`,
`.i16`, `.i32` for `uint8_t`, `uint16_t`, `uint32_t`; `.i32` at the 64-bit kinds, where no
conversion `narrowToNat?` reads it. -/
def narrowSize : Source.ScalarKind → Clight.IntSize
  | .uint8 => .i8
  | .uint16 => .i16
  | .uint32 | .uint64 | .usize => .i32

/-- **The table body of a narrow conversion computes the tagged `Nat` of every word.** For the
program of a certificate and its literal header, at every runtime interface, for every injective
naming `ident` with the premises `callee` and `object` of `uintToNat_computes`, every scalar kind
`kind` with a conversion `kind.narrowToNat? = some name` (`uint8`, `uint16`, `uint32`) and every
word `w` of that kind: the call of `UIntHeaderClight.toNatFunction (narrowSize kind) ident` on the
Clight value of `w` (`Header.scalarValue`) `Computes` `.long (taggedWord (kind.wordToNat w))`, and
`kind.wordToNat w < smallNatBound lean64`. There is no additional small-Nat-bound premise on the
word. -/
theorem uintToNat_computes_word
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    {ident : String → Clight.Ident} (injective : Function.Injective ident)
    (callee : ident "lean_usize_to_nat" = header.literalIds.usizeToNat)
    (object : ident "lean_object" = LP64ClightContext.sourceIdentifier "lean_object")
    {kind : Source.ScalarKind} {name : Lean.Name} (named : kind.narrowToNat? = some name)
    (w : kind.Word) :
    LeanCodegen.Runtime.Header.Inline.Computes program runtime
        (UIntHeaderClight.toNatFunction (narrowSize kind) ident)
        [Header.scalarValue kind w] (.long (taggedWord (kind.wordToNat w))) ∧
      kind.wordToNat w < LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 := by
  rcases Source.ScalarKind.narrowToNat?_eq_some named with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · show LeanCodegen.Runtime.Header.Inline.Computes program runtime
        (UIntHeaderClight.toNatFunction .i8 ident) [.int w.toUInt32] (.long (taggedWord w.toNat))
      rw [← UInt8.toNat_toUInt32 w]
      exact uintToNat_computes certified program checkedProgramInput header runtime injective
        callee object .i8 (LeanCodegen.Runtime.Header.Inline.UIntWidth.uint8.canonical w)
    change w.toNat < 2 ^ 63
    exact Nat.lt_of_lt_of_le (UInt8.toBitVec w).isLt
      (Nat.pow_le_pow_right (by decide) (by decide))
  · refine ⟨?_, ?_⟩
    · show LeanCodegen.Runtime.Header.Inline.Computes program runtime
        (UIntHeaderClight.toNatFunction .i16 ident) [.int w.toUInt32] (.long (taggedWord w.toNat))
      rw [← UInt16.toNat_toUInt32 w]
      exact uintToNat_computes certified program checkedProgramInput header runtime injective
        callee object .i16 (LeanCodegen.Runtime.Header.Inline.UIntWidth.uint16.canonical w)
    change w.toNat < 2 ^ 63
    exact Nat.lt_of_lt_of_le (UInt16.toBitVec w).isLt
      (Nat.pow_le_pow_right (by decide) (by decide))
  · refine ⟨uintToNat_computes certified program checkedProgramInput header runtime injective
      callee object .i32 rfl, ?_⟩
    change w.toNat < 2 ^ 63
    exact Nat.lt_of_lt_of_le (UInt32.toBitVec w).isLt
      (Nat.pow_le_pow_right (by decide) (by decide))

/-- The Clight functions of the calls of `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat`: at every
name whose canonical name (`Source.canonical`) is the conversion of a kind (`narrowToNatKind?`, the
names `Source.Model.narrowToNatNames`), that is `UIntN.toNat` and its alias `UIntN.toBitVec` with
the same C function `lean_uintN_to_nat`, the table body `UIntHeaderClight.toNatFunction` at the
size of that kind (`narrowSize`) over the naming `ident`; `none` at every other name. -/
def uintToNatFunctions (ident : String → Clight.Ident) (name : Lean.Name) :
    Option Clight.Function :=
  (narrowToNatKind? (Source.canonical name)).map fun kind =>
    UIntHeaderClight.toNatFunction (narrowSize kind) ident

/-- **The calls of `UInt8.toNat`, `UInt16.toNat` and `UInt32.toNat` refine at every runtime
interface, for every word.** For the program of a certificate and its literal header, at every
runtime interface, for every injective naming `ident` of the C names (`injective`) under which
`lean_usize_to_nat` names the header's `lean_usize_to_nat` (`callee`) and `lean_object` the LP64
structure `lean_object` (`object`), and for every module `P` that declares no constant whose
canonical name is one of the conversions (`undeclared`): the modeled externs (`Source.Model.prim`)
refine (`CallsRefine`) over `uintToNatFunctions ident`. These are all the premises; there is no
additional small-Nat-bound premise on the word. A call of a conversion is the step
`Source.Model.Prim.uintToNat` (`Prim.toCanonical`, `Prim.uintToNat_inv`) on a word of its kind; it
keeps the state, and `clightCallRun_tagged` from `uintToNat_computes_word` is its `ClightCallRun`.
The theorem covers the three widths at once and every program of a certificate; certify supplies
`LP64ClightContext.sourceIdentifier` with `LP64ClightContext.sourceIdentifier_injective`,
`sourceIdentifier_usizeToNat` and `rfl`. -/
theorem callsRefine_uintToNat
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
    (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {ident : String → Clight.Ident} (injective : Function.Injective ident)
    (callee : ident "lean_usize_to_nat" = header.literalIds.usizeToNat)
    (object : ident "lean_object" = LP64ClightContext.sourceIdentifier "lean_object")
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ∉ Source.Model.narrowToNatNames) :
    CallsRefine program runtime projectionIds P (uintToNatFunctions ident)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  rw [uintToNatFunctions] at mapped
  cases found : narrowToNatKind? (Source.canonical name) with
  | none => rw [found] at mapped; cases mapped
  | some kind =>
    rw [found] at mapped
    cases mapped
    have named := narrowToNat?_of_narrowToNatKind? found
    obtain ⟨scalar, w, rfl, word, rfl, rfl⟩ :=
      Source.Model.Prim.uintToNat_inv named (Source.Model.Prim.toCanonical call)
    obtain rfl := Source.ScalarKind.scalar_of_word? word
    obtain ⟨computes, small⟩ :=
      uintToNat_computes_word certified program checkedProgramInput header runtime injective
        callee object named w
    refine ⟨fun _ => rfl, clightCallRun_tagged (kind := kind) small computes ?_⟩
    rintro ⟨d, member, rfl⟩
    exact absurd (Source.ScalarKind.mem_narrowToNatNames named) (undeclared d member)

end LeanCodegen.CompCert.V318.Concrete.Runtime.Clight1Literal
