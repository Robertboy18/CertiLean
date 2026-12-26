/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Whole
import CertiLeanTest.Certify.ModuleParts
import CertiLeanTest.Certify.RouteWord

/-!
# One program for certificates with and without a large literal

A claim about a function with a natural literal from `2 ^ 32` on is about the program of its C file
and `lean_uint64_to_nat`, which the literal calls (`Closing.Input.withWords`). A claim about another
function is about its C file alone. A module has functions of both kinds, and one program of the
module has to serve both certificates.

* `whole_differs`: the programs of the certificates of `RouteWord.farther`, which has the literal
  `2 ^ 40`, and of `RouteWord.onto` are of the two kinds.
* `exists_program`: **one program contains both of them**, has an initial memory and has one code
  map (`Closing.Input.exists_program_whole`).
* `exists_world`: **the two functions are a closed world of such a program**, each from its own
  certificate. So each may apply closures of the other.
-/

namespace CertiLeanTest.Certify.MixedWords

open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open RouteWord ModuleParts

/-- The input of the certificate of `farther`. -/
noncomputable abbrev fartherInput : Closing.Input := farther.certified.worlds.input

/-- The input of the certificate of `onto`. -/
noncomputable abbrev ontoInput : Closing.Input := onto.certified.worlds.input

/-- The program of the first certificate is its C file with the two entries, and the C file has none
of them. The program of the second one is its C file. -/
theorem whole_differs :
    fartherInput.whole = fartherInput.file.merge (Closing.wordUnit fartherInput.file) ∧
      (∀ entry ∈ Closing.wordEntries, entry.1 ∉ fartherInput.file.definitions.map Prod.fst) ∧
        ontoInput.whole = ontoInput.file :=
  ⟨rfl, by decide +kernel, rfl⟩

/-- The two inputs, whose functions keep their local names. -/
noncomputable def inputs : List (Closing.Input × Closing.Input.LocalNames) :=
  [(fartherInput, ⟨[], nofun⟩), (ontoInput, ⟨[], nofun⟩)]

/-- **One program contains the programs of both certificates**, has an initial memory and has one
code map. -/
theorem exists_program :
    ∃ program : CheckedProgram,
      (program.input.ContainsUpToLocals fartherInput.whole ∧
        program.input.ContainsUpToLocals ontoInput.whole) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, ∀ input ∈ inputs,
            CodePointers program (input.1.resolved.context input.1.runtime) codes := by
  obtain ⟨program, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program_whole inputs (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (by decide +kernel) (List.pairwise_pair.mpr (by decide +kernel))
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (by decide +kernel)
      (List.forall_mem_cons.mpr ⟨.inr rfl, List.forall_mem_singleton.mpr (.inl rfl)⟩)
  simp only [inputs, List.forall_mem_cons] at contains
  exact ⟨program, ⟨contains.1, contains.2.1⟩, starts, codes, named⟩

/-- The two functions with the data of their claims. -/
inductive Member : RouteFunction → Prop
  | farther : Member farther.certified.worlds.route_function
  | onto : Member onto.certified.worlds.route_function

/-- **The two functions are a closed world of one program**, each from its own certificate, for all
answers `gives` of foreign calls. No module partially applies a function. -/
theorem exists_world (gives : Source.Model.ForeignAnswers) :
    ∃ program : CheckedProgram, (∃ memory, Global.initialMemory program.input = some memory) ∧
      ∃ world : HeaderWorld need program (headerRouteBase (.tables gives) program),
        world.functions = Member ∧ world.Closed := by
  obtain ⟨program, ⟨words, file⟩, starts, _⟩ := exists_program
  have no_tables : ∀ ⦃f⦄, Member f → f.externs.on ≠ true := fun _ member => by
    cases member <;> exact Bool.false_ne_true
  -- Match the generated contract selection directly, before reducing its registry.
  have contracts : ∀ ⦃f⦄, Member f → ∀ ⦃entry⦄, entry ∈ f.contracts → entry ∈ Closing.mapContracts := by
    intro f member entry found
    cases member with
    | farther => exact Closing.selectedContracts_subset found
    | onto => exact absurd found List.not_mem_nil
  refine ⟨program, starts, World.ofFiles (contracts := contracts) starts (.base (fun _ => rfl) program) rfl Member
      (fun _ member on => absurd on (no_tables member)) fun
    | _, .farther => ⟨_, _, farther.certified.worlds.certified_in, words, covers⟩
    | _, .onto => ⟨_, _, onto.certified.worlds.certified_in, file, covers⟩, rfl, ?_⟩
  have empty : ∀ {f}, Member f → modulePaps f.P = [] := fun
    | .farther => (by decide +kernel : modulePaps [fartherInput.declaration] = [])
    | .onto => (by decide +kernel : modulePaps [ontoInput.declaration] = [])
  intro _ member name applied
  rw [empty member] at applied
  cases applied

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms whole_differs exists_program exists_world

end CertiLeanTest.Certify.MixedWords
