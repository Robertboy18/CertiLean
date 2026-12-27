/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing

/-!
# The filtered input of a unit that defines `lean_dec`

A unit that defines an internal `lean_dec`, as `OfNatClight.ofBitVecUnit` does, fails
`Evaluation.globalsCheck`, since the LP64 header declares `lean_dec` external, and has no
`Evaluation.Checks`. The lowering adds no `lean_dec` to a unit. Against the LP64 header without the
declarations that the unit defines (`Program.HeaderBoundary.withoutDefined`), it can pass the checks
of `Evaluation.DefinedChecks`. This file gives the certifier's steps for such a unit:

* `Evaluation.definedGlobalsTest`: the fields `own`, `disjoint` and `resolved` of
  `Evaluation.DefinedChecks` and the check `definesOnly` of `Closing.Input` (the unit defines no
  header declaration outside `Closing.definableHeaderNames`) as one `Bool`, which the kernel
  evaluates in one declaration;
* `Evaluation.definedChecks_of_definedGlobalsTest_of_eq`: from the test on an evaluation equal to
  `e` and the rendering equation, `e.DefinedChecks facts r` and the `definesOnly` check;
* `Closing.Input.ofDefinedChecks`: the `filtered` input of `Config.lp64` (the Clight1 header) from
  them, whose header `Closing.Input.header` is the filtered header;
* `Closing.Input.header_mem_of_kept`: a definition of the LP64 header that the lowered unit does
  not define is a definition of the program of every input with `inlineClosure = false`, filtered
  or not; the certifier passes it for the external `lean_unbox` of the `ofNat` and comparison
  slices of a filtered input.

Scope: the LP64 configuration with the Clight1 header (`inlineClosure = false`); the inline-closure
header defines `lean_dec` itself and has no filtered input (`Closing.Input.clight1`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

namespace Evaluation

/--
The fields `own`, `disjoint` and `resolved` of `Evaluation.DefinedChecks` for the evaluation `e`
under the context `context`, the CompCert helpers `helpers` and the header `header`, and the check
that the lowered definitions of `e` define no declaration of `header` outside
`Closing.definableHeaderNames` (`Program.HeaderBoundary.definesOnly`), as one test. `own` and
`disjoint` are tested by the numbers `Clight.Positive.number` of the names in one pass each, as in
`Evaluation.globalsCheck`: `KeyTrie.nodupCheck`, and lookups in the trie `KeyTrie.ofNumbers` of the
numbers of the helpers and the filtered header `header.withoutDefined e.lowered.definitions`, which
the kernel computes from `header`.
-/
def definedGlobalsTest (context : ToClight.Context)
    (helpers : List (Clight.Ident × Clight.GlobDef)) (header : Program.HeaderBoundary)
    (e : Evaluation) : Bool :=
  KeyTrie.nodupCheck (((e.lowered.stringGlobals ++ e.lowered.definitions).map Prod.fst).map
      Clight.Positive.number) &&
    ((((e.lowered.stringGlobals ++
        Program.withoutRepeatedDeclarations
          (header.withoutDefined e.lowered.definitions).definitions
          e.lowered.definitions).map Prod.fst).map Clight.Positive.number).all fun n =>
      !(KeyTrie.ofNumbers (((helpers ++
        (header.withoutDefined e.lowered.definitions).definitions).map Prod.fst).map
          Clight.Positive.number)).hasNumber n) &&
    decide (Program.unresolvedHeaderCallees context e.lowered.definitions
      (helpers ++ e.lowered.stringGlobals ++
        (header.withoutDefined e.lowered.definitions).definitions ++ e.lowered.definitions) =
          []) &&
    header.definesOnly LP64ClightContext.context e.lowered.definitions Closing.definableHeaderNames

/--
The checks `Evaluation.DefinedChecks facts r` of the evaluation `e` of `r` and the `definesOnly`
check of `Closing.Input`, from the rendering equation of its sections and
`definedGlobalsTest cfg.context facts.helpers facts.header e = true`. It holds for every
configuration, facts, recording and evaluation.
-/
theorem definedChecks_of_definedGlobalsTest {cfg : Config} {facts : cfg.Facts} {r : Recording}
    {e : Evaluation} (render_eq : e.sections.render = r.initializationText)
    (checked : definedGlobalsTest cfg.context facts.helpers facts.header e = true) :
    e.DefinedChecks facts r ∧
      facts.header.definesOnly LP64ClightContext.context e.lowered.definitions
        Closing.definableHeaderNames = true := by
  simp only [definedGlobalsTest, ↓all_not_hasNumber_ofNumbers, hasNumber_ofNumbers_eq_any,
    nodupCheck_eq_natNodupCheck,
    Clight.Positive.number_eq_toNat, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact ⟨⟨render_eq, nodup_of_natNodupCheck_map _ checked.1.1.1,
    not_mem_of_natDisjointCheck_map _ checked.1.1.2, checked.1.2⟩, checked.2⟩

/--
`definedChecks_of_definedGlobalsTest` with the test run on an evaluation `e'` equal to `e`. The
certifier passes for `e'` the evaluation with each source identifier computed from the list of its
characters, as for `Evaluation.checks_of_globalsCheck_of_eq`.
-/
theorem definedChecks_of_definedGlobalsTest_of_eq {cfg : Config} {facts : cfg.Facts}
    {r : Recording} {e e' : Evaluation} (render_eq : e.sections.render = r.initializationText)
    (e_eq : e = e')
    (checked : definedGlobalsTest cfg.context facts.helpers facts.header e' = true) :
    e.DefinedChecks facts r ∧
      facts.header.definesOnly LP64ClightContext.context e.lowered.definitions
        Closing.definableHeaderNames = true :=
  definedChecks_of_definedGlobalsTest render_eq (by subst e_eq; exact checked)

end Evaluation

namespace Closing

/--
The `filtered` input of the function at `index` of an evaluation under `Config.lp64` (the Clight1
header, `inlineClosure = false`) whose `Evaluation.DefinedChecks` hold against the header of
`Config.lp64WithFacts false` and whose lowered definitions define no header declaration outside
`definableHeaderNames` (`definable`): its header `Input.header` is the LP64 header without the
declarations that the lowered definitions define (`Program.HeaderBoundary.withoutDefined`). The
certifier builds it when the unit defines the internal `lean_dec`
(`Evaluation.definedChecks_of_definedGlobalsTest_of_eq`).
-/
noncomputable def Input.ofDefinedChecks (recording : Recording) (evaluation : Evaluation)
    (valid : evaluation.Valid (Config.lp64With false) recording)
    (checks : evaluation.DefinedChecks (Config.lp64WithFacts false) recording)
    (definable :
      (Config.lp64WithFacts false).header.definesOnly LP64ClightContext.context
        evaluation.lowered.definitions definableHeaderNames = true)
    (index : Nat) (index_lt : index < evaluation.definitions.length) : Input where
  recording := recording
  evaluation := evaluation
  inlineClosure := false
  valid := valid
  checks := checks
  filtered := true
  kept := Bool.noConfusion
  clight1 _ := rfl
  definable := definable
  index := index
  index_lt := index_lt
  whole := Closing.file evaluation false true
  contains := file_contains_self (filtered := true) valid checks nofun
  starts := file_initialMemory_exists (filtered := true) valid checks nofun fun _ => rfl

/-- The input `Input.ofDefinedChecks` is `filtered`. -/
theorem Input.ofDefinedChecks_filtered (recording : Recording) (evaluation : Evaluation)
    (valid : evaluation.Valid (Config.lp64With false) recording)
    (checks : evaluation.DefinedChecks (Config.lp64WithFacts false) recording)
    (definable :
      (Config.lp64WithFacts false).header.definesOnly LP64ClightContext.context
        evaluation.lowered.definitions definableHeaderNames = true)
    (index : Nat) (index_lt : index < evaluation.definitions.length) :
    (Input.ofDefinedChecks recording evaluation valid checks definable index index_lt).filtered =
      true :=
  rfl

/--
A definition of the LP64 header (`lp64Header`) at `identifier` that the lowered definitions of
`input` do not define (`kept`) is a definition of the program of `input` when
`input.inlineClosure = false`, whether `input` is `filtered` or not: it is in the filtered header
(`Program.HeaderBoundary.mem_withoutDefined`), which is `input.header` (`Input.header_eq`). The
certifier passes it for the external `lean_unbox` of a filtered input, where
`Closing.Input.header_mem` needs an input that is not `filtered`.
-/
theorem Input.header_mem_of_kept (input : Input) {identifier : Clight.Ident}
    {definition : Clight.GlobDef} (lp64 : input.inlineClosure = false)
    (lookup : lp64Header.definitions.lookup identifier = some definition)
    (kept :
      Program.definesDeclaration input.evaluation.lowered.definitions (identifier, definition) =
        false) :
    (identifier, definition) ∈ input.program.input.definitions := by
  have full : (identifier, definition) ∈
      (Config.lp64WithFacts input.inlineClosure).header.definitions := by
    rw [lp64]
    exact mem_of_lookup lookup
  have member : (identifier, definition) ∈ input.header.definitions := by
    rw [← input.header_eq]
    exact Program.HeaderBoundary.mem_withoutDefined full kept
  exact input.programCertificate.headerDefinition_mem member

end Closing

end CertiLean.EndToEnd
