/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.CallChain.Mid
import CertiLeanExamples.DropExport.Certificate
import CertiLeanExamples.FirstExport.Certificate
import CertiLeanExamples.JoinLit.Certificate
import CertiLeanExamples.KeepOpt.Certificate
import CertiLeanExamples.MkPair32.Certificate
import CertiLeanExamples.PairWith.Certificate
import CertiLeanExamples.ToneOf.Certificate
import CertiLeanExamples.EmptyByte.Certificate
import CertiLeanExamples.ExitSeven.Certificate
import CertiLeanExamples.FieldOf.Field
import CertiLeanExamples.FlipLoop.Certificate
import CertiLeanExamples.FlipLoop.Execution
import CertiLeanExamples.ShiftLoop.Certificate
import CertiLeanExamples.ShiftLoop.Execution
import CertiLeanExamples.WrapOf.Execution
import CertiLeanExamples.ShiftLoop.Certified
import CertiLean.Simulation.Dispatcher
import CertiLean.Tactic.Axioms
import CertiLeanExamples.WrapOf.IncludesFor

section

/-!
# Facts of the closed examples

Each example below states a fact of a closed example in the example's namespace, with the opens of
the file that stated it:

* the declaration names passed to `emitCForDecls` for `ExitSeven`, `FlipLoop`, `ShiftLoop` and
  `WrapOf`, the name of `shiftLoop`'s C function and the arity of `ExitSeven.entryPoint`, each by
  `decide +kernel` (the arity at the named derived instance `EntryPointClight.instDecidableEqMainArity`);
* the membership of `emptyByte`'s C function in the checked program, `Evaluation.Valid.mem_program`
  at `EmptyByte.lookup_identifier`;
* the run of `wrapOf`'s body on `x` under `closedPrimitives`, `WrapOf.wrapOfClosedSourceRun` with
  its final state left existential;
* the emitted-name certificates (`OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate`)
  of the lowered C functions of `leaf`, `mid`, `field` and `wrap`, for every runtime and
  continuation, from their placements, emissions and kernel-checked declaration facts;
* the parameters of the emitter context at `_start` of `FlipLoop` and `ShiftLoop`, by
  `kernel_rfl`.

These statements restate the retired declarations `ExitSeven.declarationNames_eq`,
`FlipLoop.declarationNames_eq`, `ShiftLoop.declarationNames_eq`, `WrapOf.declarationNames_eq`,
`ShiftLoop.function_name`, `ExitSeven.entryPoint_arity`, `EmptyByte.function_mem`,
`WrapOf.wrapOfClosedSourceExecution`, `CallChain.leafFunctionNames`, `CallChain.midFunctionNames`,
`FieldOf.fieldFunctionNames`, `WrapOf.wrapFunctionNames`, `FlipLoop.currentParameters_eq` and
`ShiftLoop.currentParameters_eq`, which no declaration of the library uses.
-/

namespace CertiLean.EndToEnd.ExitSeven

open Lean

/-- The declaration names passed to `emitCForDecls` are `main` and its boxed constant. -/
example : declarationNames = #[`main, `main._boxed_const_1] := by
  decide +kernel

end CertiLean.EndToEnd.ExitSeven

namespace CertiLean.EndToEnd.ExitSeven

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain

/-- The generated `run_main` calls `_lean_main` with no list of arguments. The derived `DecidableEq`
instance of `EntryPointClight.MainArity` decides it; no declaration of the library uses that
instance, and type-class synthesis leaves no trace in a compiled term or an `.ilean` file, so the
example names it. -/
example : entryPoint.arity = .one :=
  @of_decide_eq_true _ (EntryPointClight.instDecidableEqMainArity _ _) (by decide +kernel)

end CertiLean.EndToEnd.ExitSeven

namespace CertiLean.EndToEnd.FlipLoop

open Lean

/-- The declaration names passed to `emitCForDecls` are `flipLoop`. -/
example : declarationNames = #[``flipLoop] := by
  decide +kernel

end CertiLean.EndToEnd.FlipLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean

/-- The declaration names passed to `emitCForDecls` are `shiftLoop`. -/
example : declarationNames = #[``shiftLoop] := by
  decide +kernel

end CertiLean.EndToEnd.ShiftLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The C name of `shiftLoop`'s function. -/
example :
    function.definition.name = "lp_certiLean_CertiLean_EndToEnd_ShiftLoop_shiftLoop" := by
  decide +kernel

end CertiLean.EndToEnd.ShiftLoop

namespace CertiLean.EndToEnd.WrapOf

open Lean

/-- The declaration names passed to `emitCForDecls` are `wrapOf` and `wrap`, in this order. -/
example : declarationNames = #[``wrapOf, ``wrap] := by
  decide +kernel

end CertiLean.EndToEnd.WrapOf

namespace CertiLean.EndToEnd.EmptyByte

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- `emptyByte`'s C function is a definition of the checked program. -/
example :
    (identifier, .function (.internal lowered.function)) ∈
      checked.input.definitions :=
  valid.mem_program Config.lp64Facts checks (mem_of_lookup lookup_identifier)

end CertiLean.EndToEnd.EmptyByte

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The run of `wrapOf`'s body on `x` under `closedPrimitives` returns the object that `wrap`'s
body allocates, in some final state. -/
example (x : UInt32) :
    ∃ finalState,
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty (wrapOfEntryState x)
        wrapOfCode
        (.returned (wrapOutcome (Source.Model.enter (wrapOfEntryState x)) x).1 finalState) :=
  ⟨_, wrapOfClosedSourceRun x⟩

end CertiLean.EndToEnd.WrapOf

namespace CertiLean.EndToEnd.CallChain

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-- The emitted function of `leaf`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      leafContext leafLowered.function where
  code := boxSomeCode boxLet
  lowered := leafLowered
  continuation := continuation
  placement := leafPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context CallChain.runtime
  declaration := leafDeclaration
  info := leafInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := leafRequireFunction_eq
  active := by decide +kernel
  value_eq := leafValue_eq
  emission := leafDefinition_eq

/-- The emitted function of `mid`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      midContext midLowered.function where
  code := midCode
  lowered := midLowered
  continuation := continuation
  placement := midPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context CallChain.runtime
  declaration := midDeclaration
  info := midInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := midRequireFunction_eq
  active := by decide +kernel
  value_eq := midValue_eq
  emission := midDefinition_eq

end

end CertiLean.EndToEnd.CallChain

namespace CertiLean.EndToEnd.FieldOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-- The emitted function of `field`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      fieldContext fieldLowered.function where
  code := fieldCode
  lowered := fieldLowered
  continuation := continuation
  placement := fieldPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context FieldOf.runtime
  declaration := fieldDeclaration
  info := fieldInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := fieldRequireFunction_eq
  active := by decide +kernel
  value_eq := fieldValue_eq
  emission := fieldDefinition_eq

end

end CertiLean.EndToEnd.FieldOf

namespace CertiLean.EndToEnd.WrapOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-- The emitted function of `wrap`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
example
    (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      wrapContext wrapLowered.function where
  code := boxSomeCode boxLet
  lowered := wrapLowered
  continuation := continuation
  placement := wrapPlacement runtime continuation
  function_eq := rfl
  baseContext := resolved.context WrapOf.runtime
  declaration := wrapDeclaration
  info := wrapInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := wrapRequireFunction_eq
  active := by decide +kernel
  value_eq := wrapValue_eq
  emission := wrapDefinition_eq

end

end CertiLean.EndToEnd.WrapOf

namespace CertiLean.EndToEnd.FlipLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.LoopParameters

/-- The parameters of the emitter context at `_start` are `b` and `x`. -/
example :
    directContext.currentParameters.toList = [bParameter, xParameter] := by
  kernel_rfl

end CertiLean.EndToEnd.FlipLoop

namespace CertiLean.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.LoopParameters

/-- The parameters of the emitter context at `_start` are `b`, `x` and `y`. -/
example :
    directContext.currentParameters.toList = [bParameter, xParameter, yParameter] := by
  kernel_rfl

end CertiLean.EndToEnd.ShiftLoop

namespace CertiLean.EndToEnd

#guard DropExport.recording.output.toOption == some DropExport.output
#guard FirstExport.recording.output.toOption == some FirstExport.output
#guard JoinLit.recording.output.toOption == some JoinLit.output
#guard KeepOpt.recording.output.toOption == some KeepOpt.output
#guard MkPair32.recording.output.toOption == some MkPair32.output
#guard PairWith.recording.output.toOption == some PairWith.output
#guard ToneOf.recording.output.toOption == some ToneOf.output

end CertiLean.EndToEnd

end

section

/-!
# Tests for the closed theorem of `shiftLoop`

`shiftLoop b x y` calls itself once on `false`, `y` and `y` when `b` is `true`, and returns `x`.
Its generated C function assigns `b = _x_4` and `x = y`, leaves `y` unchanged, and jumps back to
`_start` instead of calling itself. `execution_closed` at the fixed runtime `dispatcher checked`
relates the call of that function to every source execution of the body under the closed calls of
the module; `returns` at that runtime reads off the returned byte. The examples
instantiate them at concrete bytes, instantiate the generic self tail recursion
`SelfTailFunction.closedRecursive` at `shiftLoop`, and check their axioms. The last example is
the statement of the retired `casesReady`.
-/

namespace CertiLeanTest.EndToEnd.ShiftLoop

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.EndToEnd.ShiftLoop

/-- The source run of the body on `true`, `7` and `9` makes the closed self call and returns `9`;
the call of the generated C function on `1`, `7` and `9` takes Clight1 steps to a state related
to that result. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ finalState entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
          (Clight1FunctionEntry checked (dispatcher checked))
          (.calling (.internal lowered.function) [.int 1, .int 7, .int 9] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked (dispatcher checked) closedPrimitives
          projectionIds continuation.callContinuation entryLocals rootAllocation
          (.returned (.scalar (.uint8 9)) finalState) targetState := by
  have result : shiftLoop true 7 9 = 9 := by simp [shiftLoop]
  obtain ⟨finalState, sourceRun⟩ := sourceExecution true 7 9
  rw [result] at sourceRun
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    execution_closed true 7 9 (dispatcher checked) projectionIds initialMemory continuation
      sourceRun
  exact ⟨finalState, entryLocals, rootAllocation, traces, targetState, steps, related⟩

/-- On `true`, `7` and `9` the function jumps back to `_start` once and returns `9`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 1, .int 7, .int 9] continuation
          initialMemory)
        traces (.returning (.int 9) continuation.callContinuation finalMemory) := by
  have result : shiftLoop true 7 9 = 9 := by simp [shiftLoop]
  have run := returns true 7 9 (dispatcher checked) initialMemory continuation
  rw [result] at run
  exact run

/-- On `false`, `200` and `1` the function returns `200` without jumping. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) [.int 0, .int 200, .int 1] continuation
          initialMemory)
        traces (.returning (.int 200) continuation.callContinuation finalMemory) := by
  have result : shiftLoop false 200 1 = 200 := by simp [shiftLoop]
  have run := returns false 200 1 (dispatcher checked) initialMemory continuation
  rw [result] at run
  exact run

/-- The generic self tail recursion at `shiftLoop`: its body is a located recursive simulation
over the closed module `[declaration]` in every continuation. -/
example (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked)))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked (dispatcher checked)))
    (rootAllocation : BlockAllocation)
    (sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)) :
    LocatedRecursive checked (dispatcher checked) closedPrimitives projectionIds directContext
      lowered continuation continuation targetLocals rootAllocation JoinEnv.empty sourceResult
      (LoopParameters.loopCode trueArm) [] :=
  (selfTailFunction (dispatcher checked)).closedRecursive

/-- The statement of the retired `casesReady`: `codeReady` proves this
premise in place by `cases_ready` (`cases_code_ready`). The `cases` on `b` has one alternative for
each constructor of `Bool`. -/
example :
    CasesReady globals
      (.mk ``UInt8 uint8 (uniqFVarId 1)
        ⟨[.ctorAlt (constructor ``Bool.false 0) (.return (uniqFVarId 2)),
          .ctorAlt (constructor ``Bool.true 1) trueArm]⟩) := by
  cases_ready [globals, constructor]

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sourceExecution returns execution_closed

end CertiLeanTest.EndToEnd.ShiftLoop

end

section

/-!
# Tests for the closed theorem of `WrapOf`

`wrapOf x := wrap x`, where the generated C function of `wrapOf` calls the one of `wrap`, which
allocates `Option.some (lean_box x)`. `wrapOfReturns_some_dispatcher` reads that object off the
call of `wrapOf`'s function over the fixed runtime `dispatcher checked`; the examples instantiate
it at concrete words and check its axioms.
-/

/- `externalNames` and `externalNames_called` (moved here from
CertiLeanExamples/WrapOf/IncludesFor.lean, where no other declaration used them; the text is the same,
elaborated in that file's context: its `open`s and the namespaces it sees). The definition keeps the old one
under its frozen name `CertiLeanTest.EntryCheckBase.CertiLean.EndToEnd.WrapOf.externalNames` (the frozen
name stands for the old full name, so the theorem's statement is the old one). -/
namespace CertiLeanTest.EndToEnd.WrapOf

open Lean
open CertiLean
open CertiLean.EndToEnd
open CertiLean.EndToEnd.WrapOf
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.Source.Claim (namedFundef)

/-- The C names of the external functions that `wrap` calls. -/
def _root_.CertiLeanTest.EntryCheckBase.CertiLean.EndToEnd.WrapOf.externalNames : List String :=
  ["lean_box_uint32", "lean_alloc_ctor", "lean_ctor_set"]

open CertiLeanTest.EntryCheckBase.CertiLean.EndToEnd.WrapOf

/-- Each name of `externalNames` defines an external function of `CalledExternal` in
`checked` (the premise of the named check `Source.Claim.externalCallsClosed_of_names`, as the
last example of this file uses it). -/
theorem externalNames_called : ∀ name ∈ externalNames, ∀ {fundef : Clight.Fundef},
    namedFundef checked name = some fundef →
      ∃ function argumentTypes resultType convention,
        fundef = .external function argumentTypes resultType convention ∧
          CalledExternal function := by
  have box : namedFundef checked "lean_box_uint32" =
      some (.external (ScalarBoxing.boxExternal clightContext .uint32)
        (ScalarBoxing.boxClightParameters clightContext .uint32)
        (ScalarBoxing.boxClightResult clightContext .uint32) Clight.defaultCallingConvention) := by
    kernel_rfl
  have allocCtor : namedFundef checked "lean_alloc_ctor" =
      some (.external (ConstructorAllocation.external clightContext)
        ConstructorAllocation.clightParameters
        (RuntimeHeaderClight.objectPointerType clightContext) Clight.defaultCallingConvention) := by
    kernel_rfl
  have ctorSet : namedFundef checked "lean_ctor_set" =
      some (.external (ObjectSet.setterExternal clightContext)
        (ObjectSet.setterClightParameters clightContext) .void
        Clight.defaultCallingConvention) := by
    kernel_rfl
  intro name member fundef hfundef
  simp only [externalNames, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rw [box] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inl rfl⟩
  · rw [allocCtor] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inr (.inl rfl)⟩
  · rw [ctorSet] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inr (.inr rfl)⟩

end CertiLeanTest.EndToEnd.WrapOf

namespace CertiLeanTest.EndToEnd.WrapOf

open Lean
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EndToEnd
open CertiLean.EndToEnd.WrapOf
open CertiLeanTest.EntryCheckBase.CertiLean.EndToEnd.WrapOf

/-- The call of `wrapOf`'s generated C function on `7` returns a pointer to an `Option.some`
block with reference count `1` whose field holds `lean_box(7)`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal wrapOfLowered.function) [.int 7] continuation initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 1) ∧
      Memory.dereference dispatcherIds.objectPointerType
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord (7 : UInt32).toNat)) :=
  wrapOfReturns_some_dispatcher 7 initialMemory continuation

/-- The largest word: the field holds `lean_box(0xFFFFFFFF)`. -/
example (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal wrapOfLowered.function) [.int 0xFFFFFFFF] continuation
          initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      Memory.dereference dispatcherIds.objectPointerType
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord (0xFFFFFFFF : UInt32).toNat)) := by
  obtain ⟨traces, finalMemory, block, steps, -, -, -, -, field⟩ :=
    wrapOfReturns_some_dispatcher 0xFFFFFFFF initialMemory continuation
  exact ⟨traces, finalMemory, block, steps, field⟩

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms wrapOfReturns_some_dispatcher wrapOfExecution_closed
  closedPrimitives_callsRefine

/-- `CallArgumentTypes.erased`: an erased argument, emitted as `lean_box(0)` at the object pointer
type, before the argument of the call of `wrap` at `wrap`'s parameter type. -/
example :
    CallArgumentTypes wrapOfContext [.erased, .fvar (uniqFVarId 4)]
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context, WrapOf.uint32Type] :=
  .erased (.cons (sourceType := uint32) (surfaceType := .uint32) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) .nil)

/-- The closure of `wrapOf`'s and `wrap`'s C functions under calls into themselves and into the
three hand-listed external functions, through the named check (`Source.Claim.namesClosedCheck`):
the statement that the base `calledExternals_eq` and the kernel check of `callsClosedCheck` replaced in
`WrapOf/IncludesFor.lean`, one application of `Source.Claim.externalCallsClosed_of_names`. -/
example (runtime : Concrete.Runtime.Interface) :
    ClightSemantics.ExternalCallsClosed (clightModel checked runtime)
      (Clight1FunctionEntry checked runtime) (Source.Claim.NamedFunctions checked functionNames)
      CalledExternal (Source.Claim.namedCallee checked (externalNames ++ functionNames)) :=
  Source.Claim.externalCallsClosed_of_names
    (definitionNamesNodup_of programCertificate checked_input) (by kernel_rfl) externalNames_called

end CertiLeanTest.EndToEnd.WrapOf

end
