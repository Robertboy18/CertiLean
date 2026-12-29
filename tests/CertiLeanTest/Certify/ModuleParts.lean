/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Union
import CertiLean.Tactic.Certify.Route.Everywhere

/-!
# Certificates of several functions of one Lean module

The C file of a certificate has the function and what it needs, so two functions of one Lean module
have different C files. The claims are about every program that contains the C file, and here one
program contains three of them:

* `onSevens` applies its argument to a constant that the module initializer computes, so its C file
  has another initializer than the others (`initializers_differ`);
* `onFirst` and `onSecond` apply their arguments to different large literals, and the string global
  of one file is not in the other (`strings_differ`);
* `exists_program`: one program contains the three C files, has an initial memory and has one code
  map;
* `exists_world`: the three functions are a closed world of every such program, each from its own
  certificate.

These files have no function in common. `everything` calls the three functions, so its C file
defines them too, in the order `onSevens`, `onFirst`, `onSecond`. Lean numbers the local variables
of a C file over all of its functions, so a function has other local variables where more of them
stand before it:

* `onSevens` is the first function of both files and has the same definition in both.
  `exists_program_shared`: one program contains the C files of `everything` and `onSevens`;
* `parameters_differ`: `onFirst` has other parameters in the C file of `everything` than in its own.
  `not_both`: no program contains the C files of `everything` and `onFirst` as they are;
* `exists_program_upToLocals`: **one program contains the C files of `everything` and `onFirst` up to
  the names of local variables**. The claims are about such programs, and `exists_shared_world`: the
  two functions are a closed world of every such program, each from its own certificate.
-/

namespace CertiLeanTest.Certify.ModuleParts

open Lean
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A constant that the module initializer computes, by a call of an extern. -/
def sevens : Array Nat := Array.replicate 3 7

/-- Applies its first argument to the constant `sevens`. -/
def onSevens (f : Array Nat → List Nat → List Nat) (xs : List Nat) : List Nat := f sevens xs

/-- Applies its first argument to a literal, whose C file has a string with its digits. -/
def onFirst (f : Int → List Nat → List Nat) (xs : List Nat) : List Nat :=
  f 100000000000000000000 xs

/-- Applies its first argument to another literal. -/
def onSecond (f : Int → List Nat → List Nat) (xs : List Nat) : List Nat :=
  f 200000000000000000000 xs

/-- Calls the three functions, so its C file defines them too. -/
def everything (f : Array Nat → List Nat → List Nat) (g h : Int → List Nat → List Nat)
    (xs : List Nat) : List Nat := onSevens f (onFirst g (onSecond h xs))

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere onSevens

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere onFirst

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere onSecond

/-- info: #assert_axioms: checked 20, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere everything

/-- The C file of `onSevens`. -/
noncomputable abbrev sevensFile : Clight.ProgramInput := onSevens.certified.input.file

/-- The C file of `onFirst`. -/
noncomputable abbrev firstFile : Clight.ProgramInput := onFirst.certified.input.file

/-- The C file of `onSecond`. -/
noncomputable abbrev secondFile : Clight.ProgramInput := onSecond.certified.input.file

/-- The C file of `everything`. -/
noncomputable abbrev wholeFile : Clight.ProgramInput := everything.certified.input.file

/-- The functions of a C file that initialize its module. -/
def initializers (file : Clight.ProgramInput) : List Clight.GlobDef :=
  (file.definitions.filter fun
    | (_, .function (.internal function)) => Program.isModuleInitializer function
    | _ => false).map Prod.snd

/-- **A function `f(uint8_t builtin)` without the result type of an initializer is none**, so a program
that contains its C file has its body. -/
theorem not_initializer (convention : Clight.CallingConvention) (size : Clight.IntSize)
    (sign : Clight.Signedness) (attributes : Clight.Attr) (body : Clight.Statement) :
    Program.isModuleInitializer {
      returnType := .int size sign attributes, callingConvention := convention
      parameters := [(EmitC.LP64ClightContext.sourceIdentifier "builtin",
        .int .i8 .unsigned Clight.noAttr)]
      variables := [], temporaries := [], body } = false :=
  Bool.and_false _

/-- **The C files initialize the module differently**: only one of the three has the constant
`sevens`. -/
theorem initializers_differ :
    initializers sevensFile ≠ initializers firstFile ∧
      initializers firstFile = initializers secondFile := by
  decide +kernel

/-- **The files of the two literals have one string each, at different names.** -/
theorem strings_differ :
    onFirst.certified.input.evaluation.lowered.stringGlobals.length = 1 ∧
      onSecond.certified.input.evaluation.lowered.stringGlobals.length = 1 ∧
        ∀ entry ∈ onFirst.certified.input.evaluation.lowered.stringGlobals,
          entry.1 ∉ secondFile.definitions.map Prod.fst := by
  decide +kernel

/-- **One program contains the three C files**, has an initial memory and has one code map. -/
theorem exists_program :
    ∃ program : CheckedProgram,
      (program.input.Contains sevensFile ∧ program.input.Contains firstFile ∧
        program.input.Contains secondFile) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, ∀ input ∈ [onSevens.certified.input, onFirst.certified.input,
            onSecond.certified.input],
              CodePointers program (input.resolved.context input.runtime) codes := by
  obtain ⟨program, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program
      [onSevens.certified.input, onFirst.certified.input, onSecond.certified.input]
      (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_cons.mpr ⟨by kernel_rfl,
        List.forall_mem_singleton.mpr (by kernel_rfl)⟩⟩)
      (by decide +kernel)
  simp only [List.forall_mem_cons] at contains
  exact ⟨program, ⟨contains.1, contains.2.1, contains.2.2.1⟩, starts, codes, named⟩

/-! ## C files that define the same function -/

/-- The definition that a C file has at the identifier `name`, when it is more than a declaration. -/
noncomputable def functionsAt (file : Clight.ProgramInput) (name : Clight.Ident) :
    List Clight.GlobDef :=
  (file.definitions.filter fun entry => decide (entry.1 = name) && entry.2.isKept).map Prod.snd

/-- The parameters of a C function. -/
def parameters : Clight.GlobDef → List Clight.Ident
  | .function (.internal function) => function.parameters.map Prod.fst
  | _ => []

/-- The identifiers of local variables. -/
def locals (names : List String) : List (Option Clight.Ident) :=
  names.map LP64ClightContext.context.identifier

/-- **`onFirst` has other parameters in the C file of `everything` than in its own.** Lean numbers
the local variables of a C file over all of its functions, and `onSevens` stands before `onFirst` in
the C file of `everything`. -/
theorem parameters_differ :
    (functionsAt firstFile onFirst.certified.input.identifier).map
        (fun definition => (parameters definition).map some) = [locals ["v_f_4_", "v_xs_5_"]] ∧
      (functionsAt wholeFile onFirst.certified.input.identifier).map
        (fun definition => (parameters definition).map some) =
          [locals ["v_f_12_", "v_xs_13_"]] := by
  decide +kernel

/-- **No program contains the C files of `everything` and `onFirst` as they are.** It would have two
definitions of `onFirst`. -/
theorem not_both {program : Clight.ProgramInput} (whole : program.Contains wholeFile) :
    ¬ program.Contains firstFile := fun first => by
  have clash : ∃ left ∈ functionsAt wholeFile onFirst.certified.input.identifier,
      ∃ right ∈ functionsAt firstFile onFirst.certified.input.identifier, left ≠ right := by
    decide +kernel
  obtain ⟨_, left, _, right, differ⟩ := clash
  obtain ⟨⟨name, left⟩, member, rfl⟩ := List.mem_map.mp left
  obtain ⟨⟨name', right⟩, member', rfl⟩ := List.mem_map.mp right
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at member member'
  obtain ⟨member, rfl, kept⟩ := member
  obtain ⟨member', named, kept'⟩ := member'
  cases named
  exact differ (first.eq_of_mem (whole.mem member (.inl kept)) member' (.inl kept'))

/-- **One program contains the C files of `everything` and `onSevens`**, which both define
`onSevens`, and has an initial memory. It is the first function of both files, so it has the same
local variables in both. -/
theorem exists_program_shared :
    ∃ program : CheckedProgram,
      (program.input.Contains wholeFile ∧ program.input.Contains sevensFile) ∧
        ∃ memory, Global.initialMemory program.input = some memory := by
  obtain ⟨program, contains, starts, _⟩ :=
    Closing.Input.exists_program [everything.certified.input, onSevens.certified.input]
      (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (List.pairwise_pair.mpr (by decide +kernel))
  simp only [List.forall_mem_cons] at contains
  exact ⟨program, ⟨contains.1, contains.2.1⟩, starts⟩

/-! ## One program up to the names of local variables -/

/-- The files of `everything` and `onFirst` with the local names under which they agree: `onFirst` has
in its own file the names that it has in the file of `everything`. -/
noncomputable def named : List (Closing.Input × Closing.Input.LocalNames) :=
  [(everything.certified.input, ⟨[], nofun⟩),
    (onFirst.certified.input,
      .toward everything.certified.input.ownDefinitions onFirst.certified.input)]

/-- **One program contains the C files of `everything` and `onFirst` up to the names of local
variables**, has an initial memory and has one code map. No program contains both as they are
(`not_both`). -/
theorem exists_program_upToLocals :
    ∃ program : CheckedProgram,
      (program.input.ContainsUpToLocals wholeFile ∧ program.input.ContainsUpToLocals firstFile) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, ∀ input ∈ named,
            CodePointers program (input.1.resolved.context input.1.runtime) codes := by
  obtain ⟨program, contains, starts, codes, pointers⟩ :=
    Closing.Input.exists_program_upToLocals named (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (by decide +kernel) (List.pairwise_pair.mpr (by decide +kernel))
  simp only [named, List.forall_mem_cons] at contains
  exact ⟨program, ⟨contains.1, contains.2.1⟩, starts, codes, pointers⟩

/-! ## A world of three functions, each from its own certificate -/

/-- The switches of the tie that the functions need together. -/
abbrev need : RouteConfig :=
  ({ drops := true, closures := true, tags := true, scalars := true, arrays := true } : RouteNeeds)

/-- These switches cover all choices of the first five. -/
theorem covers {drops closures tags scalars arrays : Bool} :
    need.Extends ({ drops, closures, tags, scalars, arrays } : RouteNeeds) :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, id, id, id, id, id, id,
    id⟩, id⟩

/-- The three functions with the data of their claims, at the heap objects `addresses` for the
values of their once cells. -/
inductive Member (addresses : Name → Address) : RouteFunction → Prop
  | onSevens :
      Member addresses (onSevens.certified.route_function fun name => .heap (addresses name))
  | onFirst :
      Member addresses (onFirst.certified.route_function fun name => .heap (addresses name))
  | onSecond :
      Member addresses (onSecond.certified.route_function fun name => .heap (addresses name))

/-- **The three functions are a closed world of every program that contains their C files**, at any
heap objects for the values of their once cells and for any answers of foreign calls. No module
partially applies a function. -/
theorem exists_world {program : CheckedProgram} (addresses : Name → Address)
    (sevens : program.input.Contains sevensFile) (first : program.input.Contains firstFile)
    (second : program.input.Contains secondFile)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    (gives : Source.Model.ForeignAnswers) :
    ∃ world : HeaderWorld need program (headerRouteBase (.tables gives) program),
      world.functions = Member addresses ∧ world.Closed := by
  have no_tables : ∀ ⦃f⦄, Member addresses f → f.externs.on ≠ true := fun _ member => by
    cases member <;> exact Bool.false_ne_true
  refine ⟨World.ofFiles starts (.base (fun _ => rfl) program) rfl (Member addresses)
      (fun _ member on => absurd on (no_tables member)) fun
    | _, .onSevens => ⟨_, _, onSevens.certified.certified_in _ nofun, sevens.upToLocals, covers⟩
    | _, .onFirst => ⟨_, _, onFirst.certified.certified_in _ ?_, first.upToLocals, covers⟩
    | _, .onSecond => ⟨_, _, onSecond.certified.certified_in _ ?_, second.upToLocals, covers⟩,
    rfl, ?_⟩
  · intro entry member
    cases List.mem_singleton.mp member
    exact .heap _ _ rfl
  · intro entry member
    cases List.mem_singleton.mp member
    exact .heap _ _ rfl
  · have empty : ∀ {f}, Member addresses f → modulePaps f.P = [] := fun
      | .onSevens => (by decide +kernel :
          modulePaps [onSevens.certified.input.declaration] = [])
      | .onFirst => (by decide +kernel :
          modulePaps [onFirst.certified.input.declaration] = [])
      | .onSecond => (by decide +kernel :
          modulePaps [onSecond.certified.input.declaration] = [])
    intro _ member name applied
    rw [empty member] at applied
    cases applied

/-! ## A world of two functions whose files define the same function -/

/-- `everything` and `onFirst` with the data of their claims, each from its own certificate. -/
inductive SharedMember (addresses : Name → Address) : RouteFunction → Prop
  | everything :
      SharedMember addresses
        (everything.certified.route_function fun name => .heap (addresses name))
  | onFirst :
      SharedMember addresses (onFirst.certified.route_function fun name => .heap (addresses name))

/-- **`everything` and `onFirst` are a closed world of every program that contains their C files up to
the names of local variables**, for any answers of foreign calls, each from its own certificate,
though the two files define `onFirst` with other parameters (`parameters_differ`). -/
theorem exists_shared_world {program : CheckedProgram} (addresses : Name → Address)
    (whole : program.input.ContainsUpToLocals wholeFile)
    (first : program.input.ContainsUpToLocals firstFile)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    (gives : Source.Model.ForeignAnswers) :
    ∃ world : HeaderWorld need program (headerRouteBase (.tables gives) program),
      world.functions = SharedMember addresses ∧ world.Closed := by
  have no_tables : ∀ ⦃f⦄, SharedMember addresses f → f.externs.on ≠ true := fun _ member => by
    cases member <;> exact Bool.false_ne_true
  refine ⟨World.ofFiles starts (.base (fun _ => rfl) program) rfl (SharedMember addresses)
      (fun _ member on => absurd on (no_tables member)) fun
    | _, .everything => ⟨_, _, everything.certified.certified_in _ ?_, whole, covers⟩
    | _, .onFirst => ⟨_, _, onFirst.certified.certified_in _ ?_, first, covers⟩,
    rfl, ?_⟩
  · intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact .heap _ _ rfl
    · cases List.mem_singleton.mp member
      exact .heap _ _ rfl
  · intro entry member
    cases List.mem_singleton.mp member
    exact .heap _ _ rfl
  · have empty : ∀ {f}, SharedMember addresses f → modulePaps f.P = [] := fun
      | .everything => (by decide +kernel :
          modulePaps [everything.certified.input.declaration,
            onSecond.certified.input.declaration, onFirst.certified.input.declaration,
            onSevens.certified.input.declaration] = [])
      | .onFirst => (by decide +kernel :
          modulePaps [onFirst.certified.input.declaration] = [])
    intro _ member name applied
    rw [empty member] at applied
    cases applied

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_program exists_program_shared not_both exists_program_upToLocals exists_world
  exists_shared_world

end CertiLeanTest.Certify.ModuleParts
