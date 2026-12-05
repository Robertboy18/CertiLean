/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.CodePointer
import LeanCodegenTest.Header.PapInitialization

/-!
# NON-VACUITY of the global reads of an owned frame: a closure on a global code pointer

The root of a `decide` goal of the closure class allocates a closure on the global code pointer
`(void*)(f)` of a lifted lambda `f`
(`EmitC.Direct.emitPartialApplication`: the cast of the function designator of `f` to `void*`) and
hands it to its callee. This module certifies that shape on a small program, with no premise:

* `codeFunction_computes`: `lean_object *code(lean_object *x) { return x; }` `Computes` `x` at the
  silent dispatcher, from every memory.
* `exists_codeBlock`: the global `code` names a block that holds `code`.
* `rootFunction_computes`: `lean_object *root(lean_object *x) {
  t = lean_alloc_closure((void*)(code), 1, 0); r = applyOnce(t, x); return r; }` `Computes` `x`
  from every memory at `ClosureApplicationRuntimeLayer.extend globalProgram (dispatcher
  globalProgram)`, where `applyOnce(f, x) { r = lean_apply_1(f, x); return r; }`:
  `computes_of_callsReturnOwned` with the reader `rootVar` (`withCodePointers`), which reads the
  global `code` at a function type (`GlobalRead`: the name is no parameter or local variable of
  `root`, `reads_withCodePointers`), then
  `CallsReturnOwned.allocation` on the cast of that read (arity 1, no fixed argument, so the
  closure under construction is the closure object at once), `CallsReturnOwned.callPassing` with
  the closure block, and `CallsReturnOwned.applyOneExclusive` in `applyOnce` (`code` runs on
  `[x]`, then the closure block is freed).

Here `Computes` is: for every initial memory there exists a final memory preserving its existing
blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.GlobalCodeClosure

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Runtime.Header.Inline

/-- The parameter `x` of `code`. -/
abbrev codeX : Clight.Ident := .one
/-- The parameter `x` of `root`, and its temporaries: the closure `t` and the result `r` (also the
result of `applyOnce`). -/
abbrev rootX : Clight.Ident := .bit0 .one
@[inherit_doc rootX] abbrev closureTemp : Clight.Ident := .bit1 .one
@[inherit_doc rootX] abbrev resultTemp : Clight.Ident := .bit0 (.bit0 .one)
/-- The parameters `f` and `x` of `applyOnce`. -/
abbrev closureParameter : Clight.Ident := .bit1 (.bit0 .one)
@[inherit_doc closureParameter] abbrev appliedParameter : Clight.Ident := .bit0 (.bit1 .one)
/-- The global definitions: `lean_alloc_closure`, `lean_apply_1`, `code`, `applyOnce` and
`root`. -/
abbrev allocId : Clight.Ident := .bit1 (.bit1 .one)
@[inherit_doc allocId] abbrev applyId : Clight.Ident := .bit0 (.bit0 (.bit0 .one))
@[inherit_doc allocId] abbrev codeId : Clight.Ident := .bit1 (.bit0 (.bit0 .one))
@[inherit_doc allocId] abbrev applyOnceId : Clight.Ident := .bit0 (.bit1 (.bit0 .one))
@[inherit_doc allocId] abbrev rootId : Clight.Ident := .bit1 (.bit1 (.bit0 .one))

/-- `lean_object *code(lean_object *x) { return x; }`: a function of the callee type of
`lean_apply_1` at arity 1 (`ClosureApplicationRuntimeLayer.calleeFunctionType 1`), as the boxed
wrapper `_lam_0._boxed` of a lifted lambda is. -/
def codeFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(codeX, ExternalCallTotal.objectType)]
  variables := []
  temporaries := []
  body := .return (some (.variable codeX ExternalCallTotal.objectType))

/-- The function type of `code`, the type of its function designator. -/
abbrev codeType : Clight.CType := ClightSemantics.functionType codeFunction

/-- `lean_object *applyOnce(lean_object *f, lean_object *x) { r = lean_apply_1(f, x);
return r; }`: the callee that consumes the closure its caller hands over. -/
def applyOnceFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(closureParameter, ExternalCallTotal.objectType),
    (appliedParameter, ExternalCallTotal.objectType)]
  variables := []
  temporaries := [(resultTemp, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some resultTemp)
      (.variable applyId (.function (List.replicate 2 ExternalCallTotal.objectType)
        ExternalCallTotal.objectType Clight.defaultCallingConvention))
      [.variable closureParameter ExternalCallTotal.objectType,
        .variable appliedParameter ExternalCallTotal.objectType])
    (.return (some (.tempVariable resultTemp ExternalCallTotal.objectType)))

/-- The call `t = lean_alloc_closure((void*)(code), 1, 0)` in `root`: the code pointer is the
function designator of the global `code`, cast to `void*`. -/
def allocationCall : Clight.Statement :=
  .call (some closureTemp)
    (.variable allocId (.function PartialApplicationHeaderClight.allocationParameters
      ExternalCallTotal.objectType Clight.defaultCallingConvention))
    [.cast (.variable codeId codeType) RuntimeHeaderClight.voidPointerType,
      .constInt 1 RuntimeHeaderClight.uint32Type, .constInt 0 RuntimeHeaderClight.uint32Type]

/-- `lean_object *root(lean_object *x) { t = lean_alloc_closure((void*)(code), 1, 0);
r = applyOnce(t, x); return r; }`: the closure of the global `code` with no fixed argument, handed
to `applyOnce`. -/
def rootFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(rootX, ExternalCallTotal.objectType)]
  variables := []
  temporaries := [(closureTemp, ExternalCallTotal.objectType),
    (resultTemp, ExternalCallTotal.objectType)]
  body := .sequence allocationCall
    (.sequence
      (.call (some resultTemp)
        (.variable applyOnceId (ClightSemantics.functionType applyOnceFunction))
        [.tempVariable closureTemp ExternalCallTotal.objectType,
          .variable rootX ExternalCallTotal.objectType])
      (.return (some (.tempVariable resultTemp ExternalCallTotal.objectType))))

/-- The program of `code`, `applyOnce`, `root` and the header declarations of
`lean_alloc_closure` and `lean_apply_1`. -/
def globalInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(allocId, .function (.external
        (ClosureRuntimeLayer.allocationExternal LP64ClightContext.context)
        PartialApplicationHeaderClight.allocationParameters ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (applyId, .function (.external
        (ClosureApplicationRuntimeLayer.applyOneExternal LP64ClightContext.context)
        (List.replicate 2 ExternalCallTotal.objectType) ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (codeId, .function (.internal codeFunction)),
      (applyOnceId, .function (.internal applyOnceFunction)),
      (rootId, .function (.internal rootFunction))]
  publicNames := []
  main := rootId

/-- The checked program of `globalInput`. -/
def globalProgram : CheckedProgram where
  input := globalInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The runtime of the test: the dispatcher with the rules of `lean_apply_1`. -/
abbrev globalRuntime : Concrete.Runtime.Interface :=
  ClosureApplicationRuntimeLayer.extend globalProgram (dispatcher globalProgram)

set_option maxRecDepth 8000 in
/-- `code` has an execution returning its argument at the silent dispatcher. The statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks such
that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem codeFunction_computes (x : UInt64) :
    Computes globalProgram (dispatcher globalProgram).silent codeFunction [.long x] (.long x) := by
  refine computes_of_callsReturnFrom
    (var := declaredParameterValue? codeFunction.parameters [.long x])
    (by decide)
    (fun _ member => by
      simp only [codeFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member; exact .pointer _ _)
    rfl ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
    fun _ => ⟨fun _ var _ => var = declaredParameterValue? codeFunction.parameters [.long x], rfl,
      ?_⟩
  exact .tail fun _ _ _ hS => by subst hS; rfl

/-- The global `code` names a block, which holds `code`. -/
theorem exists_codeBlock : ∃ block : Block,
    (clightModel globalProgram globalRuntime).findSymbol codeId = some block ∧
      (clightModel globalProgram (dispatcher globalProgram)).findFunction
        (.pointer block Offset.zero) = some (.internal codeFunction) := by
  obtain ⟨block, symbol, found⟩ := Global.ofDefinitions_member_resolution globalInput.publicNames
    globalInput.definitions (by decide) codeId _ (.tail _ (.tail _ (.head _)))
  have same : Global.ofProgram globalProgram.input =
      Global.ofDefinitions globalInput.publicNames globalInput.definitions := rfl
  exact ⟨block, by simp [clightModel, same, symbol], by
    simp [clightModel, Global.Environment.findFunction, Global.Environment.findFunctionPointer,
      same, found]⟩

/-- The reader of the frame of `root`: the global `code` read at a function type is the pointer to
`block` (`withCodePointers`); at every other type a read is the argument of the parameter `x`. -/
def rootVar (block : Block) (x : UInt64) : Clight.Ident → Clight.CType → Option Value :=
  withCodePointers [(codeId, block)] (declaredParameterValue? rootFunction.parameters [.long x])

set_option maxRecDepth 8000 in
/-- **A closure on a global code pointer, built by the caller and applied by its callee.** The call
of `root` on `x` has an execution returning `x` at `globalRuntime`: its frame reads the global
`code` at a function type (`rootVar`, a `GlobalRead` at a name that is no parameter or local
variable of `root`, `reads_withCodePointers`), `lean_alloc_closure` on the cast of that read gives
the closure under construction of arity 1 with no value (`CallsReturnOwned.allocation`), which is
the closure object of count 1 (`ClosureInitialization.closureObject`), and the call of `applyOnce`
hands its block over (`CallsReturnOwned.callPassing`), whose `lean_apply_1` takes the exclusive rule
on it (`code` runs on `[x]`, then the closure block is freed). The statement is `Computes`: for
every initial memory there exists a final memory preserving its existing blocks such that, for every
continuation, some finite execution returns the stated value to `continuation.callContinuation` in
that final memory. -/
theorem rootFunction_computes (x : UInt64) :
    Computes globalProgram globalRuntime rootFunction [.long x] (.long x) := by
  obtain ⟨block, symbol, found⟩ := exists_codeBlock
  have includes : ClosureRuntimeLayer.Includes globalRuntime :=
    (closureRuntimeIncludes_dispatcher globalProgram).lift
      (ClosureApplicationRuntimeLayer.Call globalProgram (dispatcher globalProgram))
  refine computes_of_callsReturnOwned (var := rootVar block x)
    (by decide)
    (fun _ member => by
      simp only [rootFunction, List.mem_cons, List.not_mem_nil, or_false] at member
      subst member; exact .pointer _ _)
    rfl ⟨fun _ => rfl, trivial⟩
    (reads_withCodePointers fun code member => by
      simp only [List.mem_singleton] at member
      subst member
      exact ⟨(by decide : codeId ∉ (rootFunction.parameters ++ rootFunction.variables).map
        Prod.fst), symbol⟩)
    fun {_ _ entryTemps bodyMemory} _ => ⟨fun memory var temps => memory = bodyMemory ∧
      var = rootVar block x ∧ temps = entryTemps, ⟨rfl, rfl, rfl⟩, ?_⟩
  exact .sequence (CallsReturnOwned.allocation (result := some closureTemp) (arity := 1)
    (numFixed := 0)
    (S' := fun memory var temps =>
      ClosureInitialization bodyMemory (.pointer block Offset.zero) 1 0 [] memory ∧
      var = rootVar block x ∧
      temps = entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero))
    includes ⟨by decide, .head _, by decide⟩ (by decide) (by decide) (by decide)
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      exact ⟨_, rfl, fun _ initialization => ⟨initialization, rfl, rfl⟩⟩)
    (.next (.sequence (CallsReturnOwned.callPassing
      (S' := fun _ var temps => var = rootVar block x ∧
        temps = (entryTemps.set closureTemp (.pointer bodyMemory.nextBlock Offset.zero)).set
          resultTemp (.long x))
      ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
      (by decide)
      (fun _ member => by
        simp only [applyOnceFunction, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact .pointer _ _)
      (fun memory _ _ hS => by
        obtain ⟨initialization, rfl, rfl⟩ := hS
        refine ⟨[.pointer bodyMemory.nextBlock Offset.zero, .long x],
          fun closureBlock => closureBlock = bodyMemory.nextBlock,
          declaredParameterValue? applyOnceFunction.parameters
            [.pointer bodyMemory.nextBlock Offset.zero, .long x],
          .long x, rfl, rfl, ⟨fun _ => rfl, fun _ => rfl, trivial⟩,
          member_of_declaredParameterValue?,
          fun _ passed => by subst passed; exact ⟨Nat.le_refl _, initialization.validBlock⟩,
          fun {_ calleeTemps calleeMemory} entry => ?_,
          fun _ _ => ⟨rfl, rfl⟩⟩
        have object := (initialization.closureObject (values := [])
          (fun _ member => nomatch member)).preserved
          (Memory.functionEntry_preservesExistingBlocks globalProgram globalRuntime entry)
        refine ⟨fun memory var temps => memory = calleeMemory ∧
          var = declaredParameterValue? applyOnceFunction.parameters
            [.pointer bodyMemory.nextBlock Offset.zero, .long x] ∧ temps = calleeTemps,
          ⟨rfl, rfl, rfl⟩, ?_⟩
        exact .sequence (CallsReturnOwned.applyOneExclusive
          (S' := fun _ var temps =>
            var = declaredParameterValue? applyOnceFunction.parameters
              [.pointer bodyMemory.nextBlock Offset.zero, .long x] ∧
            temps = calleeTemps.set resultTemp (.long x))
          ⟨by decide, .tail _ (.head _), by decide⟩
          (fun applyMemory _ _ hS => by
            obtain ⟨rfl, rfl, rfl⟩ := hS
            obtain ⟨returnMemory, calleePreservation, calleeRun⟩ :=
              codeFunction_computes x applyMemory
            obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
            have internal := Concrete.InternalSteps.ofSilent calleeSteps
            have returned := object.preserved calleePreservation
            refine ⟨.pointer bodyMemory.nextBlock Offset.zero, .long x,
              .pointer block Offset.zero, [.long x], 0, codeFunction,
              bodyMemory.nextBlock, rfl, rfl, Or.inl rfl,
              ClosureObject.applyOneExclusiveCall (values := []) (argument := .long x) object
                (Nat.le_of_ble_eq_true rfl),
              found, rfl,
              .long x, returnMemory, _, calleeTraces, internal.toSteps,
              internal.traces_empty, calleePreservation.outside _,
              Memory.State.mallocFree_eq_clearRange (size := closureAllocationBytes 0)
                returned.sizeWordRead (by decide) (by decide) returned.freeable, rfl, rfl⟩)
          (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; rfl))))
      (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl⟩ := hS; rfl))))))

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms codeFunction_computes exists_codeBlock rootFunction_computes

end LeanCodegenTest.Header.GlobalCodeClosure
