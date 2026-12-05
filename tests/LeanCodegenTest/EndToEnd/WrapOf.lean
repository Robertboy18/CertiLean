/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.WrapOf.Execution
import LeanCodegen.EndToEnd.WrapOf.IncludesFor
import LeanCodegen.Tactic.Axioms

/-!
# Tests for the closed theorem of `WrapOf`

`wrapOf x := wrap x`, where the generated C function of `wrapOf` calls the one of `wrap`, which
allocates `Option.some (lean_box x)`. `wrapOfReturns_some_dispatcher` reads that object off the
call of `wrapOf`'s function over the fixed runtime `dispatcher checked`; the examples instantiate
it at concrete words and check its axioms.
-/

/- `externalNames` and `externalNames_called`, stated in the context of
LeanCodegen/EndToEnd/WrapOf/IncludesFor.lean (its `open`s and the namespaces it sees), where no other declaration
uses them. The definition has a frozen name in a separate namespace, which stands for its full name in that
module, so the theorem's statement is the original one. -/
namespace LeanCodegenTest.EndToEnd.WrapOf

open Lean
open LeanCodegen
open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.WrapOf
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.Source.Claim (namedFundef)

/-- The C names of the external functions that `wrap` calls. -/
def _root_.LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.WrapOf.externalNames : List String :=
  ["lean_box_uint32", "lean_alloc_ctor", "lean_ctor_set"]

open LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.WrapOf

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

end LeanCodegenTest.EndToEnd.WrapOf

namespace LeanCodegenTest.EndToEnd.WrapOf

open Lean
open LeanCodegen
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EndToEnd
open LeanCodegen.EndToEnd.WrapOf
open LeanCodegenTest.EntryCheckBase.LeanCodegen.EndToEnd.WrapOf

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
      Memory.dereference (ProjectionHeaderClight.objectPointerType dispatcherIds)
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
      Memory.dereference (ProjectionHeaderClight.objectPointerType dispatcherIds)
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
the statement that `calledExternals_eq` and the kernel check of `callsClosedCheck` replaced in
`WrapOf/IncludesFor.lean`, one application of `Source.Claim.externalCallsClosed_of_names`. -/
example (runtime : Concrete.Runtime.Interface) :
    ClightSemantics.ExternalCallsClosed (clightModel checked runtime)
      (Clight1FunctionEntry checked runtime) (Source.Claim.NamedFunctions checked functionNames)
      CalledExternal (Source.Claim.namedCallee checked (externalNames ++ functionNames)) :=
  Source.Claim.externalCallsClosed_of_names
    (definitionNamesNodup_of programCertificate checked_input) (by kernel_rfl) externalNames_called

end LeanCodegenTest.EndToEnd.WrapOf
