/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.Callee

namespace CertiLean.EndToEnd.Closing.Input

open CertiLean.EmitC

/-- Entry checks for a large recording. The single table of local C names
uses a trie instead of comparing every pair of numbers. -/
def indexedChecks (input reference : Input) : Bool :=
  input.isCode &&
    joinLineCheck input.routeValueCheck (joinLineGlobals input.directContext input.code)
      (input.cParameters.map (·.fvarId)) (input.cParameters.map (·.fvarId)) [] input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck &&
    KeyTrie.nodupCheck (((localCNames reference.resolved.internalized.locals).map Prod.snd).map
      stringNat) && input.externNameCheck

/-- The trie decides exactly the same distinctness property on the shared
names. All the remaining checks are those of the counted route. -/
theorem of_indexedChecks (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).indexedChecks reference = true) :
    input.RouteCalleeReady := by
  apply input.of_routeChecksWith reference same evaluation_eq
  rw [indexedChecks, nodupCheck_eq_natNodupCheck] at checked
  exact checked

end CertiLean.EndToEnd.Closing.Input
