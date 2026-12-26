/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.Callee
import CertiLean.EndToEnd.NameIndex
import CertiLean.CompCert.V318.PositiveNumber

namespace CertiLean.EndToEnd.Closing.Input

open Lean CertiLean.EmitC CertiLean.CompCert.V318

/-!
The local table normally contains only numbered binders. In that case the
last decimal field of each rendered name can establish distinctness before
rendering. No step assumes that the compiler chose fresh binder names.
-/

/-- A binder ending in a numeric component has a final decimal field,
even when the prefix is anonymous (the emitter starts every local with `v_`). -/
private theorem numbered (p : Name) (n : Nat) :
    ∃ left : String, Direct.binderName (.num p n) = left ++ "_" ++ n.repr ++ "_" := by
  cases p with
  | anonymous =>
    refine ⟨"v", ?_⟩
    simp [Direct.binderName_eq, Mangle.name, Mangle.nameAux, String.append_assoc,
      show "v_" = "v" ++ "_" by decide +kernel]
  | str p s =>
    exact ⟨"v_" ++ Mangle.nameAux (.str p s), by
      simp [Direct.binderName_eq, Mangle.name, Mangle.nameAux, String.append_assoc]⟩
  | num p k =>
    exact ⟨"v_" ++ Mangle.nameAux (.num p k), by
      simp [Direct.binderName_eq, Mangle.name, Mangle.nameAux, String.append_assoc]⟩

/-- Read backwards from the final underscore up to the previous underscore. -/
private def finalDigits (name : String) : List Char :=
  name.toList.reverse.tail.takeWhile (· != '_')

/-- The backward scan stops at the separator since no decimal digit is an underscore. -/
private theorem finalDigits_numbered (p : Name) (n : Nat) :
    finalDigits (Direct.binderName (.num p n)) = n.repr.toList.reverse := by
  obtain ⟨s, h⟩ := numbered p n
  have digits : ∀ c ∈ n.repr.toList.reverse, (c != '_') = true := by
    intro c hc
    apply bne_iff_ne.mpr
    rintro rfl
    simp at hc
  rw [finalDigits, h]
  simp only [String.toList_append, show "_".toList = ['_'] by decide +kernel, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.tail_cons]
  rw [List.takeWhile_append_of_pos digits]
  simp

/-- Equality of emitted C binder names ending in numbers implies equality of
those numbers. The rest of the names need not come from the same prefix. -/
theorem binderNumber_eq {p q : Name} {n m : Nat}
    (same : Direct.binderName (.num p n) = Direct.binderName (.num q m)) : n = m := by
  have h := congrArg finalDigits same
  rw [finalDigits_numbered, finalDigits_numbered, List.reverse_inj, String.toList_inj] at h
  exact Nat.repr_injective h

/-- The raw names in the order of `localCNames`, before rendering. -/
private def rawBinders (locals : Resolve.LocalTable) : List Name :=
  locals.letDecls.map (·.2.binderName) ++ locals.params.map (·.2.binderName) ++
    locals.funDecls.map (·.2.binderName)

/-- Try a bit set for numeric suffixes. The residue bounds its size, and a
collision or a nonnumeric name leaves the ordinary full-name test to run. -/
private def suffixesDistinct : List Name → Nat → Bool
  | [], _ => true
  | .num _ n :: rest, seen =>
    let bit := n % 4096
    !seen.testBit bit && suffixesDistinct rest (seen ||| (1 <<< bit))
  | _, _ => false

/-- The accumulator separates the rendered names in the tail from all
numeric suffixes already seen. No assumption of compiler freshness is needed. -/
private theorem suffixesDistinct_sound {names : List Name} {seen : Nat}
    (ok : suffixesDistinct names seen = true) :
    (names.map Direct.binderName).Nodup ∧
      ∀ p n, Direct.binderName (.num p n) ∈ names.map Direct.binderName →
        seen.testBit (n % 4096) = false := by
  induction names generalizing seen with
  | nil => simp
  | cons a rest ih =>
    cases a with
    | anonymous | str => contradiction
    | num p n =>
      rw [suffixesDistinct, Bool.and_eq_true, Bool.not_eq_true'] at ok
      obtain ⟨nodup, sep⟩ := ih ok.2
      constructor
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun mem => ?_, nodup⟩
        have h := sep p n mem
        simp [Nat.testBit_or, Nat.testBit_shiftLeft] at h
      · intro q m mem
        rw [List.map_cons, List.mem_cons] at mem
        rcases mem with same | mem
        · rw [binderNumber_eq same]
          exact ok.1
        · have h := sep q m mem
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
          exact h.1

/-- Use a verified numbering of binders when available, falling back to the
UTF-8 encoding of the actual C names whenever that test is inconclusive. -/
private def localNamesIndexed (input : Input) : Bool :=
  let locals := input.resolved.internalized.locals
  suffixesDistinct (rawBinders locals) 0 ||
    KeyTrie.nodupCheck (((localCNames locals).map Prod.snd).map stringNat)

/-- The numeric shortcut and its fallback decide exactly the original local-name check. -/
private theorem localNamesIndexed_eq (input : Input) :
    localNamesIndexed input = input.localNamesCheck := by
  unfold localNamesIndexed
  dsimp only
  rw [nodupCheck_eq_natNodupCheck]
  cases h : suffixesDistinct (rawBinders input.resolved.internalized.locals) 0 with
  | false => rfl
  | true =>
    rw [Bool.true_or, NameIndex.localNamesCheck_eq, eq_comm]
    apply decide_eq_true
    simpa [rawBinders, localCNames, List.map_append, Function.comp_def] using
      (suffixesDistinct_sound h).1

/-- Use the recursor form of the positive identifier's number and index larger lists. -/
private def namesIndexed (input : Input) : Bool :=
  let variables := input.function.parameters ++ input.function.variables
  let numbers := (variables.map Prod.fst).map Clight.Positive.number
  if numbers.length < 64 then natNodupCheck numbers else KeyTrie.nodupCheck numbers

/-- Indexing does not change the decision about repetition. -/
private theorem namesIndexed_eq (input : Input) : namesIndexed input = input.namesCheck := by
  simp [namesIndexed, Clight.Positive.number_eq_toNat, nodupCheck_eq_natNodupCheck, namesCheck]

/-- Entry checks with the recording-wide name check supplied separately. -/
def entryChecksWithNames (input : Input) (names : Bool) : Bool :=
  input.isCode &&
    joinLineCheck input.routeValueCheck (joinLineGlobals input.directContext input.code)
      (input.cParameters.map (·.fvarId)) (input.cParameters.map (·.fvarId)) [] input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesIndexed &&
    names && input.externNameCheck

/-- The same entry checks with local names shared across the recording. -/
def indexedChecks (input reference : Input) : Bool :=
  input.entryChecksWithNames reference.localNamesIndexed

/-- The shortcuts preserve both acceptance and rejection, including on arbitrary
local tables and on functions with duplicate parameter or variable identifiers. -/
theorem indexedChecks_eq (input reference : Input) :
    input.indexedChecks reference = input.routeChecksWith reference := by
  rw [indexedChecks, entryChecksWithNames, localNamesIndexed_eq, namesIndexed_eq]
  rfl

/-- Use the indexed checks to discharge exactly the counted callee obligations. -/
theorem of_indexedChecks (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).indexedChecks reference = true) :
    input.RouteCalleeReady := by
  apply input.of_routeChecksWith reference same evaluation_eq
  rw [indexedChecks_eq] at checked
  exact checked

/-- Initializers share the local C names of their reader's recording.
Reuse the reader's distinctness proof while checking each initializer's
own body, parameters, function, entry, local variables and external name. -/
theorem of_checkedRecording (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (ready : reference.RouteCalleeReady)
    (checked : (input.withEvaluation evaluation evaluation_eq).entryChecksWithNames true = true) :
    input.RouteCalleeReady := by
  apply input.of_routeChecksWith reference same evaluation_eq
  have names : reference.localNamesCheck = true := by
    rw [NameIndex.localNamesCheck_eq]
    exact decide_eq_true ready.localNamesNodup
  rw [routeChecksWith, names]
  rw [entryChecksWithNames, namesIndexed_eq] at checked
  exact checked

end CertiLean.EndToEnd.Closing.Input
