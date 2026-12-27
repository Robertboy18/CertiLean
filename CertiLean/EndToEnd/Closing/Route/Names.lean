/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.PositiveNumber
public import CertiLean.EndToEnd.Closing.Route.Callee
public import CertiLean.EndToEnd.NameIndex

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open Lean CertiLean.EmitC CertiLean.CompCert.V318

/-!
The local table normally contains only numbered binders. In that case the
last decimal field of each rendered name can establish distinctness before
rendering. No step assumes that the compiler chose fresh binder names.

The name of the declaration is looked up in an index of the modeled externs
(`externNameIndexed`) before it is compared with each of them.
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
private def suffixesDistinct (width : Nat) : List Name → Nat → Bool
  | [], _ => true
  | .num _ n :: rest, seen =>
    let bit := n % width
    !seen.testBit bit && suffixesDistinct width rest (seen ||| (1 <<< bit))
  | _, _ => false

/-- The accumulator separates the rendered names in the tail from all
numeric suffixes already seen. No assumption of compiler freshness is needed. -/
private theorem suffixesDistinct_sound {width : Nat} {names : List Name} {seen : Nat}
    (ok : suffixesDistinct width names seen = true) :
    (names.map Direct.binderName).Nodup ∧
      ∀ p n, Direct.binderName (.num p n) ∈ names.map Direct.binderName →
        seen.testBit (n % width) = false := by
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

/-- Dense suffixes of a large recording need more than 4096 distinct bits.
Bound the space by the number of binders, even for enormous suffixes.
A collision merely selects the full test. -/
private def numberedNames (names : List Name) : Bool :=
  suffixesDistinct (max 4096 (2 * names.length)) names 0

/-- Use a verified numbering of binders when available, falling back to the
UTF-8 encoding of the actual C names whenever that test is inconclusive. -/
@[no_expose] def localNamesIndexed (input : Input) : Bool :=
  let locals := input.resolved.internalized.locals
  numberedNames (rawBinders locals) ||
    KeyTrie.nodupCheck (((localCNames locals).map Prod.snd).map stringNat)

/-- The numeric shortcut and its fallback decide exactly the original local-name check. -/
theorem localNamesIndexed_eq (input : Input) :
    localNamesIndexed input = input.localNamesCheck := by
  unfold localNamesIndexed
  dsimp only
  rw [nodupCheck_eq_natNodupCheck]
  cases h : numberedNames (rawBinders input.resolved.internalized.locals) with
  | false => rfl
  | true =>
    unfold numberedNames at h
    rw [Bool.true_or, NameIndex.localNamesCheck_eq, eq_comm]
    apply decide_eq_true
    simpa [rawBinders, localCNames, List.map_append, Function.comp_def] using
      (suffixesDistinct_sound h).1

/-- Use the recursor form of the positive identifier's number and index larger lists. -/
def namesIndexed (input : Input) : Bool :=
  let variables := input.function.parameters ++ input.function.variables
  let numbers := (variables.map Prod.fst).map Clight.Positive.number
  if numbers.length < 64 then natNodupCheck numbers else KeyTrie.nodupCheck numbers

/-- Indexing does not change the decision about repetition. -/
theorem namesIndexed_eq (input : Input) : namesIndexed input = input.namesCheck := by
  simp [namesIndexed, Clight.Positive.number_eq_toNat, nodupCheck_eq_natNodupCheck, namesCheck]

/-! ## Names of modeled externs -/

/-- The numbers (`Name.index`) of the names of the modeled externs, in a tree by their remainder
modulo 65521 (`KeyTrie.ofNumbers`). It is a literal, which the interpreter computes when this module
is elaborated. -/
private def primNumbers : KeyTrie Nat Unit := by
  run_tac do
    let index := KeyTrie.ofNumbers (Source.primNames.map Name.index)
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr index)

/-- The index has the number of every modeled extern. -/
private theorem hasNumber_of_mem {name : Name} (listed : name ∈ Source.primNames) :
    primNumbers.hasNumber (Name.index name) = true := by
  have checked :
      (Source.primNames.all fun name => primNumbers.hasNumber (Name.index name)) = true := by
    decide +kernel
  exact List.all_eq_true.mp checked name listed

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- Whether a modeled extern has the name `name`, by one lookup. A name whose number none of them has
is not one of them. Different names can have one number, so a name whose number is in the index is
compared with all of them. -/
@[no_expose] def isPrimName (name : Name) : Bool :=
  primNumbers.hasNumber (Name.index name) && decide (name ∈ Source.primNames)

/-- The lookup decides whether the name is in the list, for every name. -/
theorem isPrimName_eq (name : Name) : isPrimName name = decide (name ∈ Source.primNames) := by
  by_cases listed : name ∈ Source.primNames
  · rw [isPrimName, hasNumber_of_mem listed, Bool.true_and]
  · rw [isPrimName, decide_eq_false listed, Bool.and_false]

end ByteComparisons

/-- `externNameCheck` by one lookup. -/
def externNameIndexed (input : Input) : Bool :=
  !isPrimName input.declaration.name

/-- The lookup does not change the decision about the name of the declaration. -/
theorem externNameIndexed_eq (input : Input) : externNameIndexed input = input.externNameCheck := by
  simp only [externNameIndexed, isPrimName_eq, externNameCheck, decide_not]
  exact congrArg not (decide_eq_decide.mpr Iff.rfl)

/-- Share the resolver for local parameters. Only the local table of
`reference` is used by `calleeEntryAt`. -/
def entryChecksAt (input reference : Input) (names : Bool) : Bool :=
  input.isCode &&
    joinLineCheck input.routeValueCheck (joinLineGlobals input.directContext input.code)
      (input.cParameters.map (·.fvarId)) (input.cParameters.map (·.fvarId)) [] input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryAt reference && input.namesIndexed &&
    names && input.externNameIndexed

/-- A successful readiness test with indexed names passes the original check.
The decomposition holds for every input. The other conditions are unchanged. -/
theorem of_indexedNames (check : Input → Bool) (test : Input → Bool → Bool → Bool)
    (same : ∀ i, check i = test i i.namesCheck i.localNamesCheck) (i : Input)
    (ok : test i i.namesIndexed i.localNamesIndexed = true) : check i = true := by
  rw [namesIndexed_eq, localNamesIndexed_eq] at ok
  exact (same i).trans ok

/-- Entry checks with the recording-wide name check supplied separately. -/
def entryChecksWithNames (input : Input) (names : Bool) : Bool :=
  input.entryChecksAt input names

/-- Share the resolver and the local-name test across members of one recording. -/
def sharedChecks (input reference : Input) : Bool :=
  input.entryChecksAt reference reference.localNamesIndexed

/-- The same entry checks with local names shared across the recording. -/
def indexedChecks (input reference : Input) : Bool :=
  input.entryChecksWithNames reference.localNamesIndexed

/-- The shortcuts preserve both acceptance and rejection, including on arbitrary
local tables and on functions with duplicate parameter or variable identifiers. -/
theorem indexedChecks_eq (input reference : Input) :
    input.indexedChecks reference = input.routeChecksWith reference := by
  rw [indexedChecks, entryChecksWithNames, entryChecksAt, calleeEntryAt, localNamesIndexed_eq, namesIndexed_eq,
    externNameIndexed_eq]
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
  rw [entryChecksWithNames, entryChecksAt, calleeEntryAt, namesIndexed_eq, externNameIndexed_eq] at checked
  exact checked

/-- The line checks of an initializer. Every member of a publication sequence
uses the same input for checking the recording's table of local C names. -/
def indexedLineChecks (input reference : Input) : Bool :=
  input.isCode &&
    lineCheck (lineGlobals input.directContext input.code) (input.cParameters.map (·.fvarId))
      input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesIndexed &&
    reference.localNamesIndexed && input.externNameIndexed

/-- Members of one recording have the same local table. Both indexed name
checks agree with the original tests, including when a name is repeated. -/
theorem indexedLineChecks_eq (input reference : Input) (same : input.recording = reference.recording) :
    input.indexedLineChecks reference = input.lineCalleeCheck := by
  have locals : reference.resolved.internalized.locals = input.resolved.internalized.locals :=
    congrArg (fun r : Recording => r.internalized.locals) same.symm
  rw [indexedLineChecks, namesIndexed_eq, localNamesIndexed_eq, externNameIndexed_eq, lineCalleeCheck]
  unfold localNamesCheck
  rw [locals]

/-- Recover the full line certificate from the shared check on the quoted
evaluation. The kernel checks the recording and evaluation equalities. -/
theorem of_indexedLineChecks (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).indexedLineChecks reference = true) :
    input.LineCalleeReady := by
  rw [withEvaluation_eq, indexedLineChecks_eq input reference same] at checked
  exact input.of_lineCalleeCheck checked

end CertiLean.EndToEnd.Closing.Input
