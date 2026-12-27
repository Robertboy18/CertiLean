/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.LinkOrder
public import CertiLean.EmitC.ModuleInitializer
public import CertiLean.Runtime.Lowering.LP64
public import CertiLean.ToClight.FunctionBody

/-!
# The Clight functions that initialize a module

`isModuleInitializer` recognizes the functions `lean_object* initialize_M(uint8_t builtin)` of a
generated C file in Clight (`Surface.FunctionDefinition.InitializesModule`). A program that the file
is linked into may have other bodies for them (`Clight.ProgramInput.LinksInto` at
`isModuleInitializer`), because the C file of the whole module initializes more constants than a file
with a part of it.

They are known by this form alone, not by their name or body. So in a C file of another origin every
function `lean_object* f(uint8_t builtin)` counts as one, and a program with another body of `f`
contains this file. In a generated file no other function has this form.

`isModuleInitializer_eq_false`: the lowering of every other definition is none of them. With
`EmitC.not_initializesModule` this covers the functions of all declarations.
-/

@[expose] public section

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318

/-- Whether the type is `lean_object *`. -/
def isObjectPointer : Clight.CType → Bool
  | .pointer (.struct name _) _ => decide (name = LP64ClightContext.sourceIdentifier "lean_object")
  | _ => false

/-- **Whether `function` has the form of the functions that initialize a module**: its one parameter
is `uint8_t builtin`, and it returns a `lean_object *`. -/
def isModuleInitializer (function : Clight.Function) : Bool :=
  (match function.parameters with
    | [(name, .int .i8 .unsigned _)] => decide (name = LP64ClightContext.sourceIdentifier "builtin")
    | _ => false) &&
  isObjectPointer function.returnType

/-- A function without parameters, for example the initializer of a closed term, initializes no
module. -/
theorem isModuleInitializer_of_parameters_eq_nil {function : Clight.Function}
    (none : function.parameters = []) : isModuleInitializer function = false := by
  simp only [isModuleInitializer, none, Bool.false_and]

/-- A function that initializes a module has one parameter, and its name is `builtin`. -/
theorem parameters_of_isModuleInitializer {function : Clight.Function}
    (initializes : isModuleInitializer function = true) :
    function.parameters.map Prod.fst = [LP64ClightContext.sourceIdentifier "builtin"] := by
  replace initializes := (Bool.and_eq_true_iff.mp initializes).1
  split at initializes
  · rename_i same
    rw [same, List.map_singleton, of_decide_eq_true initializes]
  · cases initializes

/-- **The lowering of a definition that initializes no module initializes no module.** -/
theorem isModuleInitializer_eq_false {definition : Surface.FunctionDefinition}
    {stringTable : ToClight.StringTable} {lowered : ToClight.LoweredFunction}
    (ordinary : ¬ definition.InitializesModule)
    (lowering :
      ToClight.lowerFunction LP64ClightContext.context definition stringTable = .ok lowered) :
    isModuleInitializer lowered.function = false := by
  rw [Bool.eq_false_iff]
  intro initializes
  have names := parameters_of_isModuleInitializer initializes
  apply ordinary
  lowering_cases lowering [ToClight.lowerFunction]
    with ⟨parameters, parameterState⟩ ⟨body, finalState⟩ result
  subst lowering
  replace names : parameters.map Prod.fst = [LP64ClightContext.sourceIdentifier "builtin"] := names
  -- The names of the parameters are those of the definition.
  have sources : parameters.map (fun parameter => some parameter.1) =
      definition.parameters.map fun parameter =>
        parameter.name.map LP64ClightContext.sourceIdentifier :=
    Readiness.mapM_run_ok_induction
      (motive := fun inputs _ outputs _ => outputs.map (fun parameter => some parameter.1) =
        inputs.map fun parameter => parameter.name.map LP64ClightContext.sourceIdentifier)
      (fun _ => rfl)
      (fun _ _ _ _ _ _ _ head _ tail => by
        obtain ⟨_, _, _, name, identifier, -, rfl, -⟩ := ToClight.addParameter_ok head
        cases identifier
        simp only [List.map_cons, tail, name, Option.map_some])
      hparameters
  have mapped : parameters.map (fun parameter => some parameter.1) =
      [some (LP64ClightContext.sourceIdentifier "builtin")] := by
    simpa only [List.map_map, List.map_cons, List.map_nil, Function.comp_def] using
      congrArg (List.map some) names
  have sources := sources.symm.trans mapped
  match given : definition.parameters, sources with
  | [parameter], sources =>
    obtain ⟨name, named, same⟩ := Option.map_eq_some_iff.mp (List.cons.inj sources).1
    rw [Surface.FunctionDefinition.InitializesModule, given, List.map_singleton, named,
      LP64ClightContext.sourceIdentifier_injective same]
  | [], sources => cases sources
  | _ :: _ :: _, sources => cases (List.cons.inj sources).2

/-- A definition that a program has as in the C file: it is neither a declaration nor the initializer
of a module. -/
abbrev _root_.CertiLean.CompCert.V318.Clight.GlobDef.isKept (definition : Clight.GlobDef) : Bool :=
  definition.isFinal isModuleInitializer

end CertiLean.EmitC.Program
