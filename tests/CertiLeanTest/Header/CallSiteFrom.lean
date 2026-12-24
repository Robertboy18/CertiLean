/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Header.Inline.CallSiteOwned

/-!
# NON-VACUITY of `computes_of_callsReturnFrom`

`computes_of_callsReturnFrom` (`Runtime.Header.Inline.CallSiteFrom`) has the premises of
`computes_of_callsReturn_reader` but its body premise: after each Clight1 entry, a predicate of the
states that holds of the entry state and from which the body `CallsReturnFrom` `w`. The example
below derives `computes_of_callsReturn_reader` from it, so its premises hold wherever the older
theorem's do (every header row proved by `CallsReturn`): the body premise is met by the embedding
`CallsReturn.callsReturnFrom` at the states of the reader `var` and the entry temporaries.
-/

namespace CertiLeanTest.Header.CallSiteFrom

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Runtime.Header.Inline

example {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List (clightModel program runtime).Value}
    {w : (clightModel program runtime).Value}
    {var : Clight.Ident → Clight.CType → Option (clightModel program runtime).Value}
    (namesNodup : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ClightSemantics.ByValueType parameter.2)
    (length_eq : function.parameters.length = arguments.length)
    (casted : ParametersCasted (clightModel program runtime) function.parameters arguments)
    (reads : ∀ {x t u}, var x t = some u →
      ParameterValueMember x t u function.parameters arguments)
    (body : ∀ temps, CallsReturn program runtime function var function.body [] temps w) :
    Computes program runtime function arguments w :=
  computes_of_callsReturnFrom namesNodup byValue length_eq casted reads
    fun {_ locals entryTemps _} _ =>
      ⟨_, ⟨rfl, rfl⟩, (body entryTemps).callsReturnFrom locals⟩

private abbrev word := CertiLean.EmitC.ScalarClight.uint32Type
private abbrev resultId : Clight.Ident := .bit0 .one

private def constantFunction : Clight.Function :=
  ⟨word, Clight.defaultCallingConvention, [], [], [], .return (some (.constInt 9 word))⟩

private def caller : Clight.Function :=
  ⟨word, Clight.defaultCallingConvention, [], [], [(resultId, word)], .sequence
    (.call (some resultId) (.variable .one (functionType constantFunction)) [])
    (.return (some (.tempVariable resultId word)))⟩

private def program : CheckedProgram where
  input := { compositeTypes := [], definitions := [(.one, .function (.internal constantFunction)),
    (.bit1 .one, .function (.internal caller))], publicNames := [], main := .bit1 .one }
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

theorem framedResult (runtime : Concrete.Runtime.Interface) :
    Computes program runtime caller [] (.int 9) := by
  apply computes_of_callsReturnOwned (program := program) (runtime := runtime) (function := caller)
    (arguments := []) (var := fun _ _ => none) (by decide) (by simp [caller]) rfl trivial
    (fun impossible => by cases impossible)
  intro initial locals entryTemps bodyMemory _
  refine ⟨fun _ _ _ => True, trivial, .sequence ?_⟩
  apply CallsReturnOwned.callFramed (S' := fun _ _ temps => temps resultId = some (.int 9))
    (callee := constantFunction) (target := ⟨by decide, .head _, by decide⟩)
  · intro memory var temps _
    obtain ⟨calleeLocals, calleeTemps, entered, entry⟩ :=
      functionEntry_nonempty program runtime constantFunction [] memory (by decide)
        (by simp [constantFunction]) rfl
    obtain ⟨finalMemory, free, kept⟩ := Memory.functionEntry_freeLocals program runtime entry
    refine ⟨[], .int 9, finalMemory, rfl, kept.outside _,
      ⟨⟨[runtime.emptyTrace, runtime.emptyTrace, runtime.emptyTrace], fun _ _ => ?_⟩⟩, ?_⟩
    · exact .cons (.internalFunction entry) (.cons (.returnSome .constInt rfl free) (.single .returnState))
    · simp [TempEnvironment.set]
  · apply CallsReturnOwned.next
    apply CallsReturnOwned.tail
    intro memory var temps read
    simp only [execStmt?, evalExpr?, read]
    rfl

#print axioms framedResult

end CertiLeanTest.Header.CallSiteFrom
