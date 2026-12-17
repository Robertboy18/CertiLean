/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.PositiveNumber
import CertiLean.EmitC.NumberTrie
import CertiLean.EndToEnd.Evaluation

/-!
# The global-name checks of an evaluation as one test

Three fields of `Evaluation.Checks` are finite facts about the global names
of the lowered file unit that the kernel decides: `own`, `disjoint` and
`resolved`. Decided one by one (one `decide +kernel` each), the kernel
computes the identifiers of the file unit again for each, and an identifier of
a source name is expensive to compute: the kernel decodes the name from its
UTF-8 bytes and computes 21 bits for each character. `globalsCheck` is the
conjunction of the three as one `Bool`, which the kernel evaluates in one
declaration and so computes each identifier once; `checks_of_globalsCheck`
turns `globalsCheck facts reserved e = true`, the rendering equation and the
numbers `reserved` of the prelude's names into `e.Checks facts r`, and
`checks_of_globalsCheck_of_eq` takes the test on an evaluation equal to `e`,
such as `e` with its identifiers computed from character lists rather than
strings.

`own` and `disjoint` compare names by their numbers `Clight.Positive.number` (which is
`Clight.Positive.toNat` evaluated by the recursor), in one pass each: `KeyTrie.nodupCheck` looks
each number up in a trie of the numbers after it, and the numbers of the lowered names are looked
up in the trie `KeyTrie.ofNumbers` of the reserved numbers. These tests are `natNodupCheck` and
`natDisjointCheck` (`nodupCheck_eq_natNodupCheck`, `all_not_hasNumber_ofNumbers`), which compare
every two numbers with `Nat.beq` and which the readiness checks of short name lists use.
The numbers of the names that the CompCert helpers and each LP64 header define are computed
once: `lp64ReservedNumbers` and `lp64InlineClosureReservedNumbers` are literals that the
interpreter computes
(`preludeNumbers`), and `lp64Facts_reservedNumbers` and
`lp64InlineClosureFacts_reservedNumbers` check them in the kernel from the literals of the
helpers and headers that `EndToEnd.Config` holds, rather than by running the helper and
header builders in the kernel again.
`natNodupCheck` is also the test for distinct names of the readiness check
of `Closing.Input`.
-/

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-! ## Tests on natural numbers -/

/--
Whether a list of natural numbers has no repeated member: each member is compared with
`Nat.beq` to the members after it. The kernel evaluates `Nat.beq` on two literals in one
step, so once the numbers are literals each pair costs one comparison.
-/
def natNodupCheck : List Nat → Bool
  | [] => true
  | value :: values => !values.any (Nat.beq value) && natNodupCheck values

/-- A list has no repeated member when the numbers `f` gives its members pass `natNodupCheck`. -/
theorem nodup_of_natNodupCheck_map {α : Type _} (f : α → Nat) :
    ∀ {values : List α}, natNodupCheck (values.map f) = true → values.Nodup
  | [], _ => List.nodup_nil
  | value :: values, checked => by
      simp only [List.map_cons, natNodupCheck, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false] at checked
      refine List.nodup_cons.mpr ⟨fun member => ?_, nodup_of_natNodupCheck_map f checked.2⟩
      exact checked.1 (f value) (List.mem_map_of_mem member) (Nat.beq_refl _)

/-- Whether no member of `values` is a member of `others`, compared with `Nat.beq`. -/
def natDisjointCheck (values others : List Nat) : Bool :=
  values.all fun value => !others.any (Nat.beq value)

/--
No member of `values` is a member of `others` when the numbers `f` gives the members pass
`natDisjointCheck`.
-/
theorem not_mem_of_natDisjointCheck_map {α : Type _} (f : α → Nat) {values others : List α}
    (checked : natDisjointCheck (values.map f) (others.map f) = true) :
    ∀ value ∈ values, value ∉ others := by
  intro value member otherMember
  simp only [natDisjointCheck, List.all_eq_true, Bool.not_eq_true', List.any_eq_false] at checked
  exact checked (f value) (List.mem_map_of_mem member) (f value)
    (List.mem_map_of_mem otherMember) (Nat.beq_refl _)

/-- A number is in the trie `KeyTrie.ofNumbers others` exactly when `Nat.beq` finds it in
`others`. -/
theorem hasNumber_ofNumbers_eq_any (others : List Nat) (n : Nat) :
    (KeyTrie.ofNumbers others).hasNumber n = others.any (Nat.beq n) := by
  rw [KeyTrie.hasNumber_ofNumbers, Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true]
  exact ⟨fun member => ⟨n, member, Nat.beq_refl n⟩,
    fun ⟨m, member, same⟩ => by rw [Nat.eq_of_beq_eq_true same]; exact member⟩

/-- The one-pass test `KeyTrie.nodupCheck` is `natNodupCheck` (every list of numbers). -/
theorem nodupCheck_eq_natNodupCheck : ∀ numbers : List Nat,
    KeyTrie.nodupCheck numbers = natNodupCheck numbers
  | [] => rfl
  | n :: rest => by
    rw [KeyTrie.nodupCheck_cons, nodupCheck_eq_natNodupCheck rest, Bool.and_comm,
      ← KeyTrie.hasNumber_ofNumbers, hasNumber_ofNumbers_eq_any]
    simp only [natNodupCheck]

/-- Looking every member of `values` up in the trie of `others` is `natDisjointCheck` (every two
lists of numbers). -/
theorem all_not_hasNumber_ofNumbers (values others : List Nat) :
    (values.all fun n => !(KeyTrie.ofNumbers others).hasNumber n) =
      natDisjointCheck values others := by
  simp only [hasNumber_ofNumbers_eq_any, natDisjointCheck]

/-! ## The numbers of the prelude's names -/

/--
The numbers of the names of `helpers ++ header.definitions` for the CompCert helpers and the
header that `cfg` computes, or `[]` if either computation fails.
-/
def preludeNumbers (cfg : Config) : List Nat :=
  match Program.helperDefinitions cfg.context, cfg.header with
  | .ok helpers, .ok header => ((helpers ++ header.definitions).map Prod.fst).map
      Clight.Positive.toNat
  | _, _ => []

/--
The numbers of the names that the CompCert helpers and the LP64 header define: the literal
of `preludeNumbers Config.lp64`, computed by the interpreter when this module is elaborated.
`lp64Facts_reservedNumbers` checks it in the kernel.
-/
def lp64ReservedNumbers : List Nat := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (preludeNumbers Config.lp64))

/--
The numbers of the names that the CompCert helpers and the LP64 inline-closure header define:
the literal of `preludeNumbers Config.lp64InlineClosure`, computed by the interpreter when this
module is elaborated. `lp64InlineClosureFacts_reservedNumbers` checks it in the kernel.
-/
def lp64InlineClosureReservedNumbers : List Nat := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (preludeNumbers Config.lp64InlineClosure))

/--
The numbers of the names that the CompCert helpers and the header of `Config.lp64Facts` define
are `lp64ReservedNumbers`. The kernel computes them from the literals `lp64Helpers` and
`lp64Header`.
-/
theorem lp64Facts_reservedNumbers :
    ((Config.lp64Facts.helpers ++ Config.lp64Facts.header.definitions).map Prod.fst).map
      Clight.Positive.toNat = lp64ReservedNumbers := by
  decide +kernel

/--
The numbers of the names that the CompCert helpers and the header of
`Config.lp64InlineClosureFacts` define are `lp64InlineClosureReservedNumbers`. The kernel
computes them from the literals `lp64Helpers` and `lp64InlineClosureHeader`.
-/
theorem lp64InlineClosureFacts_reservedNumbers :
    ((Config.lp64InlineClosureFacts.helpers ++
        Config.lp64InlineClosureFacts.header.definitions).map Prod.fst).map
      Clight.Positive.toNat = lp64InlineClosureReservedNumbers := by
  decide +kernel

namespace Evaluation

/--
The fields `own`, `disjoint` and `resolved` of `Evaluation.Checks` for the
evaluation `e` under `cfg` with the facts `facts`, as one test, with `reserved` for the
numbers of the names of the prelude of `facts`. A lowered definition whose number is reserved
is tested against the header with `Program.repeatsDeclaration`, and the declarations that the
header repeats are not tested for `disjoint`; the kernel compares the definitions of the header
only for those.
-/
def globalsCheck {cfg : Config} (facts : cfg.Facts) (reserved : List Nat) (e : Evaluation) :
    Bool :=
  KeyTrie.nodupCheck (((e.lowered.stringGlobals ++ e.lowered.definitions).map Prod.fst).map
      Clight.Positive.number) &&
    ((((e.lowered.stringGlobals ++ e.lowered.definitions.filter fun entry =>
        !((KeyTrie.ofNumbers reserved).hasNumber (Clight.Positive.number entry.1) &&
          Program.repeatsDeclaration facts.header.definitions entry)).map Prod.fst).map
      Clight.Positive.number).all fun n => !(KeyTrie.ofNumbers reserved).hasNumber n) &&
    decide (Program.unresolvedHeaderCallees cfg.context e.lowered.definitions
      (facts.helpers ++ e.lowered.stringGlobals ++ facts.header.definitions ++
        e.lowered.definitions) = [])

/--
The checks of the evaluation `e` of `r` under `cfg` with the facts `facts`,
from the numbers `reserved` of the prelude's names, the rendering equation of its sections
and `globalsCheck facts reserved e = true`.
-/
theorem checks_of_globalsCheck {cfg : Config} {facts : cfg.Facts} {reserved : List Nat}
    {r : Recording} {e : Evaluation}
    (reserved_eq :
      ((facts.helpers ++ facts.header.definitions).map Prod.fst).map Clight.Positive.toNat =
        reserved)
    (render_eq : e.sections.render = r.initializationText)
    (checked : globalsCheck facts reserved e = true) : e.Checks facts r := by
  subst reserved_eq
  simp only [globalsCheck, ↓all_not_hasNumber_ofNumbers, hasNumber_ofNumbers_eq_any,
    nodupCheck_eq_natNodupCheck, Clight.Positive.number_eq_toNat, Bool.and_eq_true,
    decide_eq_true_eq] at checked
  have disjoint := not_mem_of_natDisjointCheck_map _ checked.1.2
  refine ⟨render_eq, nodup_of_natNodupCheck_map _ checked.1.1, fun name member => disjoint name ?_,
    checked.2⟩
  obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
  refine List.mem_map_of_mem ?_
  rcases List.mem_append.mp entryMember with stringMember | keptMember
  · exact List.mem_append_left _ stringMember
  · obtain ⟨loweredMember, kept⟩ := List.mem_filter.mp keptMember
    simp only [Bool.not_eq_true'] at kept
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨loweredMember, by simp [kept]⟩)

/--
`checks_of_globalsCheck` with the test run on an evaluation `e'` equal to `e`. The certifier
passes for `e'` the evaluation with each source identifier computed from the list of its
characters, which the kernel evaluates without decoding strings.
-/
theorem checks_of_globalsCheck_of_eq {cfg : Config} {facts : cfg.Facts} {reserved : List Nat}
    {r : Recording} {e e' : Evaluation}
    (reserved_eq :
      ((facts.helpers ++ facts.header.definitions).map Prod.fst).map Clight.Positive.toNat =
        reserved)
    (render_eq : e.sections.render = r.initializationText) (e_eq : e = e')
    (checked : globalsCheck facts reserved e' = true) : e.Checks facts r :=
  checks_of_globalsCheck reserved_eq render_eq (by subst e_eq; exact checked)

end Evaluation

end CertiLean.EndToEnd
