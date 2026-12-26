/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Union
import CertiLean.Tactic.Certify.Certify

/-!
# A C function with two of its local variables exchanged

The C function of `mix` has the local variables `v___x_3_`, `v___x_4_` and `v___x_5_`, and each has a
block of its own in the memory. Here the first two exchange their names, in the declarations and in
the body:

* `variables_differ`: the exchange is not the renaming that changes nothing. The declarations of the
  function stay in their order, so the call allocates the same blocks in the same order;
* `freed_differently`: at the end of the call the two blocks are freed in the other order, because a
  local environment lists its variables by name;
* `not_contains`: the program with the exchange does not contain the C file of `mix` as it is.
  `contains_upToLocals`: it contains it up to the names of local variables;
* `returns`: **the call of the renamed function returns `mix x y`** in the program with the exchange,
  over every runtime and from every memory. It is the call of the certificate of `mix`, carried over by
  `CheckedProgram.renameLocals_returning`.

This is one function. The theorem that carries the call over is about every program.

A renaming can change the order of the variables in a local environment, so the relations of
`Concrete/Relocate.lean` give the variables and the freed blocks of the second frame up to a
permutation. `elements_eq` and `blocksOfLocals_eq` are the equalities that they gave for frames with the
same local names.
-/

namespace CertiLeanTest.CompCert.RenameLocals

open CertiLean CertiLean.EmitC CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The sum and the product of its arguments, combined: its C function has a local variable for each. -/
def mix (x y : UInt32) : UInt32 := (x + y) ^^^ (x * y)

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean mix

/-- The C function of `mix`. -/
noncomputable abbrev function : Clight.Function := mix.certified.function

/-- The program of `mix`. -/
noncomputable abbrev program : CheckedProgram := mix.certified.program

/-- The identifiers of local variables. -/
def locals (names : List String) : List (Option Clight.Ident) :=
  names.map LP64ClightContext.context.identifier

/-- The names of the first two local variables, each with the other one. -/
def pairs : List (Clight.Ident × Clight.Ident) :=
  match locals ["v___x_3_", "v___x_4_"] with
  | [some sum, some product] => [(sum, product), (product, sum)]
  | _ => []

/-- The exchange of the two names. -/
def names : Clight.Renaming := .ofPairs pairs (by decide +kernel)

attribute [local instance] Clight.decEqCType in
/-- **The exchange changes the declarations of the function**, and nothing in their order and types. -/
theorem variables_differ :
    function.variables.map (some ·.1) = locals ["v___x_3_", "v___x_4_", "v___x_5_"] ∧
      (function.renameLocals names).variables.map (some ·.1) =
        locals ["v___x_4_", "v___x_3_", "v___x_5_"] ∧
        (function.renameLocals names).variables.map Prod.snd = function.variables.map Prod.snd := by
  decide +kernel

/-- **The exchange changes the body of the function.** -/
theorem body_differs : (function.renameLocals names).body ≠ function.body := by
  decide +kernel

/-- An environment in which the first two of the local variables `variables` have the blocks 1 and 2,
in this order. -/
noncomputable def environment (variables : List (Clight.Ident × Clight.CType)) :
    ClightSemantics.LocalEnvironment (clightModel program Runtime.Interface.empty) :=
  match variables with
  | first :: second :: _ =>
      ((ClightSemantics.emptyLocalEnvironment _).set first.1
        (Clight.Positive.one, first.2)).set second.1 (Clight.Positive.one.bit0, second.2)
  | _ => ClightSemantics.emptyLocalEnvironment _

/-- **The blocks of the two variables are freed in the other order after the exchange**, because
`blocksOfLocals` lists them by name. -/
theorem freed_differently :
    (blocksOfLocals program.composites (environment function.variables)).map Prod.fst =
        [.one, .bit0 .one] ∧
      (blocksOfLocals program.composites
        (environment (function.renameLocals names).variables)).map Prod.fst = [.bit0 .one, .one] := by
  decide +kernel

/-- The exchange moves no name of a definition of the program. -/
theorem fixes : names.Fixes program.input := by
  unfold Clight.Renaming.Fixes
  decide +kernel

/-- The program of `mix` with the two names exchanged in every function. -/
noncomputable def exchanged : CheckedProgram := program.renameLocals fun _ => names

/-- **The program with the exchange contains the C file of `mix` up to the names of local
variables.** -/
theorem contains_upToLocals :
    exchanged.input.ContainsUpToLocals mix.certified.input.file := by
  refine ⟨fun _ => names.symm, fun _ => Clight.Renaming.fixes_renameLocals.mpr fixes.symm, ?_⟩
  show ((program.input.renameLocals fun _ => names).renameLocals fun _ => names.symm).Contains _
  rw [Clight.ProgramInput.renameLocals_symm]
  exact mix.certified.input.contains

/-- **It does not contain the file as it is**: at the name of `mix` it has another function. -/
theorem not_contains : ¬ exchanged.input.Contains mix.certified.input.file := fun contains => by
  have member : (mix.certified.input.identifier, .function (.internal function)) ∈
      program.input.definitions :=
    mix.certified.input.function_mem (by kernel_rfl)
  have same := contains.eq_of_mem (List.mem_map.mpr ⟨_, member, rfl⟩) member
    (.internal mix.certified.input.function_ordinary)
  exact body_differs (congrArg Clight.Function.body
    (Clight.Fundef.internal.inj (Clight.GlobDef.function.inj same)))

/-- **The call of the renamed function returns `mix x y` in the program with the exchange**, over every
runtime and from every memory. -/
theorem returns (runtime : Runtime.Interface) (x y : UInt32) (memory : Memory.State) :
    ∃ traces finalMemory,
      ClightSemantics.Steps (clightModel exchanged runtime) (Clight1FunctionEntry exchanged runtime)
        (.calling (.internal (function.renameLocals names)) [.int x, .int y] .stop memory) traces
        (.returning (.int (mix x y)) .stop finalMemory) := by
  obtain ⟨traces, finalMemory, run⟩ := mix.certified.returns x y runtime memory .stop
  exact ⟨traces, finalMemory, CheckedProgram.renameLocals_returning (fun _ => fixes) fixes run⟩

/-! ## Frames with the same local names -/

section SameNames

variable {blocks : Block → Block}
  {locals relocatedLocals : ClightSemantics.LocalEnvironmentData Block}
  {temps relocatedTemps : Clight.Ident → Option Value}
  (frame : FrameRelocation blocks .refl locals relocatedLocals temps relocatedTemps)
include frame

/-- The local variables of a related frame with the same local names are those of the frame, at the
relocated blocks and in the same order (`FrameRelocation.elements` at `.refl`). -/
theorem elements_eq :
    relocatedLocals.elements =
      locals.elements.map fun entry => (entry.1, blocks entry.2.1, entry.2.2) :=
  frame.elements.eq_of_pairwise
    (fun _ _ _ _ below above => absurd below (Nat.lt_asymm above))
    relocatedLocals.elementsOrdered (List.pairwise_map.mpr locals.elementsOrdered)

/-- The blocks that a related frame with the same local names frees are those of the frame, relocated
and in the same order (`FrameRelocation.blocksOfLocals` at `.refl`). -/
theorem blocksOfLocals_eq (composites : CompositeEnvironment) :
    blocksOfLocals composites relocatedLocals =
      (blocksOfLocals composites locals).map fun range => (blocks range.1, range.2) := by
  rw [blocksOfLocals, blocksOfLocals, elements_eq frame, List.map_map, List.map_map]
  rfl

end SameNames

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms freed_differently contains_upToLocals not_contains returns elements_eq
  blocksOfLocals_eq

end CertiLeanTest.CompCert.RenameLocals
