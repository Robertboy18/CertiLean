/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.ClosureWorld
import CertiLeanTest.Certify.ModuleParts

/-!
# A closed world for a function whose first claim has a premise on callbacks

`List.findSome?` applies its first argument and takes the result apart. The claim that `certilean`
adds first assumes that the closures refine and that every application returns a constructor
(`ApplicationsReturnConstructors`). The claim over all worlds has neither premise. This module shows
one situation that it is about:

* `headOf` is a callback of this module, and `List.findSome?` has the C file of another Lean module;
* `exists_program`: a program contains both C files, has an initial memory and has one code map;
* `no_applied`: neither module partially applies a function, so the claim needs no other function;
* `world`, `world_closed`: in every such program the two functions are a closed world;
* `findSome_refines`: from every caller whose arguments reach only closures of these two functions
  (`names_iff`, `roots_iff`), the C function of `List.findSome?` refines.
-/

namespace CertiLeanTest.Certify.ConditionalWorld

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open ModuleParts (need covers)

/-- The first element of a list. An exported function owns its parameters, so its closures call this
C function and no boxed version. -/
@[export certilean_test_conditional_head] def headOf (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: _ => some x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere headOf

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean List.findSome?

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere List.findSome?

/-- `headOf` with the data of its claim. -/
noncomputable abbrev headIn : RouteFunction := headOf.certified.route_function

/-- `List.findSome?` with the data of its claim. -/
noncomputable abbrev findSomeIn : RouteFunction := List.findSome?.certified.worlds.route_function

/-- The C file of `headOf`. -/
noncomputable abbrev ownFile : Clight.ProgramInput := headOf.certified.input.file

/-- The C file of `List.findSome?`. -/
noncomputable abbrev listFile : Clight.ProgramInput := List.findSome?.certified.worlds.input.file

/-- **The claim of `List.findSome?` over all worlds.** -/
example :
    findSomeIn.RefinesOverWorlds listFile
      ({ drops := true, closures := true, tags := true, scalars := false, arrays := false } :
        RouteNeeds) :=
  List.findSome?.certified.worlds.refines_over_worlds

/-- **A program contains both C files**, has an initial memory and has one code map. -/
theorem exists_program :
    ∃ program : CheckedProgram,
      (program.input.Contains listFile ∧ program.input.Contains ownFile) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, CodePointers program findSomeIn.context codes ∧
            CodePointers program headIn.context codes := by
  obtain ⟨program, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program [List.findSome?.certified.worlds.input, headOf.certified.input]
      (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (List.pairwise_pair.mpr (by decide +kernel))
  exact ⟨program,
    ⟨contains _ List.mem_cons_self, contains _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
    starts, codes, named _ List.mem_cons_self,
    named _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The functions of the world. -/
inductive Member : RouteFunction → Prop
  | findSome : Member findSomeIn
  | headOf : Member headIn

/-- **Neither module partially applies a function.** -/
theorem no_applied {f : RouteFunction} (member : Member f) : modulePaps f.P = [] := by
  cases member <;> decide +kernel

/-- Neither function has closed terms, and no other thread stores a value while one runs. -/
theorem not_found {f : RouteFunction} (member : Member f) {value : SourceValue} :
    ¬ f.Finds value := by
  rintro (⟨_, stored⟩ | others)
  · cases member <;> cases stored
  · cases member <;> exact Source.Model.ForeignAnswers.not_stores id others

section World

variable {program : CheckedProgram} (list : program.input.Contains listFile)
  (own : program.input.Contains ownFile)
  (starts : ∃ memory, Global.initialMemory program.input = some memory)
  (gives : Source.Model.ForeignAnswers)

/-- Neither function calls a table of standard externs. -/
theorem no_tables {f : RouteFunction} (member : Member f) : f.externs.on ≠ true := by
  cases member <;> exact Bool.false_ne_true

/-- The world of the two functions in a program that contains both C files, for any answers of
foreign calls. -/
noncomputable def world : HeaderWorld need program (headerRouteBase (.tables gives) program) :=
  World.ofFiles starts (.base (fun _ => rfl) program) rfl Member
    (fun _ member on => absurd on (no_tables member)) fun
    | _, .findSome => ⟨_, _, List.findSome?.certified.worlds.certified_in, list.upToLocals, covers⟩
    | _, .headOf => ⟨_, _, headOf.certified.certified_in, own.upToLocals, covers⟩

/-- **The world is closed**, because its modules partially apply no function. -/
theorem world_closed : (world list own starts gives).Closed := by
  intro _ member name applied
  rw [no_applied member] at applied
  cases applied

/-- The names of the functions of the world. -/
theorem names_iff {name : Name} :
    (world list own starts gives).Names name ↔ name = ``List.findSome? ∨ name = ``headOf := by
  constructor
  · rintro ⟨_, member, rfl⟩
    cases member with
    | findSome => exact .inl rfl
    | headOf => exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .findSome, rfl⟩
    · exact ⟨_, .headOf, rfl⟩

/-- A call of `List.findSome?` starts from its arguments alone. -/
theorem roots_iff {arguments : List SourceValue} {value : SourceValue} :
    (world list own starts gives).Roots findSomeIn arguments value ↔ value ∈ arguments := by
  constructor
  · rintro (given | found | ⟨_, member, found⟩)
    · exact given
    · exact (not_found .findSome found).elim
    · exact (not_found member found).elim
  · exact .inl

/-- **`List.findSome?` refines from every caller whose arguments reach only closures of `headOf` and
of `List.findSome?`** (`names_iff`, `roots_iff`), with any arguments captured before: its claim over
all worlds at this world, at every nesting depth, for any behavior `foreign` of all other functions
and any answers `gives` of foreign calls. The only premises are the containment of the two C files, the
initial memory of the program and its code pointers. There is none on what a callback returns. -/
theorem findSome_refines {codes : Name → Concrete.Value}
    (listCodes : CodePointers program findSomeIn.context codes)
    (ownCodes : CodePointers program headIn.context codes) {foreign : Nat → SourceCalls}
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ (world list own starts gives).Names name)
    (depth : Nat) :
    RouteWarmModuleCallRefinesFrom
      (fun arguments state =>
        state.ClosuresOf ((world list own starts gives).Roots findSomeIn arguments)
          (world list own starts gives).Names)
      codes findSomeIn.globals need
      (nestedRouteBase program (headerRouteBase (.tables gives) program) (depth + 1))
      (findSomeIn.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls findSomeIn.primitives findSomeIn.globals findSomeIn.P findSomeIn.built
            ((world list own starts gives).callsWith foreign) depth)))
      (fun _ _ _ => True) program ClosureWorld.projectionIds findSomeIn.P findSomeIn.function
      findSomeIn.declaration findSomeIn.code := by
  have tables : ∀ {f : RouteFunction}, Member f → ∀ {reserved allocation memory},
      f.Tables program reserved allocation memory := by
    intro _ member _ _ _
    cases member <;> exact ⟨fun _ _ => nofun, nofun⟩
  refine List.findSome?.certified.worlds.refines_over_worlds.refines list.upToLocals starts
    (.base (fun on => absurd on (no_tables .findSome)) program) covers (world list own starts gives)
    (world_closed list own starts gives) (world_closed list own starts gives .findSome) codes ?_ listCodes _
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => tables .findSome) (fun _ _ _ _ _ member => tables member) foreign apart depth
  intro _ member
  cases member with
  | findSome => exact listCodes
  | headOf => exact ownCodes

end World

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_program world_closed findSome_refines

end CertiLeanTest.Certify.ConditionalWorld
