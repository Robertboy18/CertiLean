/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.FunctionDefinition
public import CertiLean.EmitC.ListInduction

/-!
# The functions of a C file that initialize its module

After the functions of its declarations the C file of a Lean module has the function
`initialize_M(uint8_t builtin)`, and in the module system also `runtime_initialize_M` and
`meta_initialize_M` (`emitInitFn`, `emitLegacyInitFn`, `Lean/Compiler/LCNF/EmitC.lean` of Lean 4.37.0,
lines 1014 to 1090). They run the initializers of the imported modules and of all constants of the
file, so their bodies depend on what else the file has. A generated file with a function and what it
needs has other bodies at these names than the file of the whole module. No function of a declaration
calls them. A module with the function `main` also has the C function `main` after them, which calls
the initializer of the module (`emitMainFn`).

* `Surface.FunctionDefinition.InitializesModule`: a C function definition is one of them. Its one
  parameter is named `builtin`.
* `not_initializesModule`: the emitted function of a declaration is none of them, because the emitter
  names its parameters `_args` or `v_…` (`Direct.binderName`).

`Program/ModuleInitializer.lean` has the same for the functions of Clight.
-/

@[expose] public section

namespace CertiLean.EmitC

open Lean.Compiler.LCNF (Decl)

/-- **The C function definition initializes a module**: its one parameter is named `builtin`. -/
def Surface.FunctionDefinition.InitializesModule (definition : Surface.FunctionDefinition) : Prop :=
  definition.parameters.map (·.name) = [some "builtin"]

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/-- The names are compared by their UTF-8 bytes (`Utf8.decEq`), as in the other checks that the
kernel evaluates. -/
instance (definition : Surface.FunctionDefinition) : Decidable definition.InitializesModule :=
  inferInstanceAs (Decidable (definition.parameters.map (·.name) = [some "builtin"]))

end ByteComparisons

/-- **No emitted function initializes a module**: its parameters are named `_args` or `v_…`. -/
theorem not_initializesModule {context : Direct.Context} {declaration : Decl .impure}
    {definition : Surface.FunctionDefinition}
    (emitted :
      Direct.emitFunctionDefinition context declaration = .ok (some definition)) :
    ¬ definition.InitializesModule := by
  intro initializes
  have unfolded := emitted
  unfold Direct.emitFunctionDefinition at unfolded
  obtain ⟨info, found, -⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp unfolded
  by_cases skipped : info.hasInitAttribute || info.declarationMode = .simpleGround
  · simp only [Direct.emitFunctionDefinition, found, skipped, ite_true, Bind.bind, Pure.pure,
      Except.bind, Except.pure] at emitted
    cases emitted
  cases value : declaration.value with
  | extern =>
    simp only [Direct.emitFunctionDefinition, found, skipped, Bool.false_eq_true, ↓reduceIte, value,
      Bind.bind, Pure.pure, Except.bind, Except.pure] at emitted
    cases emitted
  | code code =>
    obtain ⟨_, parameters, _, _, -, emittedParameters, -, -, same⟩ :=
      SemanticBridge.emitFunctionDefinition_components found skipped value emitted
    cases same
    have named : some "builtin" ∈ parameters.map (·.name) := by
      rw [show parameters.map (·.name) = [some "builtin"] from initializes]
      exact List.mem_cons_self
    obtain ⟨parameter, member, name⟩ := List.mem_map.mp named
    unfold ConstructorCorrespondence.emitDefinitionParameters at emittedParameters
    simp only at emittedParameters
    split at emittedParameters
    · cases emittedParameters
      cases member
    split at emittedParameters
    · cases emittedParameters
      cases List.mem_singleton.mp member
      exact absurd (Option.some.inj name) (by decide)
    · obtain ⟨source, -, lowered⟩ :=
        Readiness.mapM_ok_exists_input emittedParameters member
      obtain ⟨_, -, same⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp lowered
      cases same
      exact Direct.binderName_ne_of_head (by simp) (Option.some.inj name)

end CertiLean.EmitC
