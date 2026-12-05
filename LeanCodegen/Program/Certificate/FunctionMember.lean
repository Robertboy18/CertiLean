/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Certificate

/-!
# The function of an emitted declaration in a certified complete program

`Program.Certificate.emittedAssembledFunction_mem` places the lowering of every emitted
declaration in the assembled program, at the string table that the lowering of the file reached
before that function. `Certificate.function_mem` names that function without the table: when the
lowered function does not depend on the input string table, as for a definition without string
literals, the assembled program defines the identifier of the definition's C name as that
function. The hypothesis on the table is one closed equation of functions, which the kernel checks
by unfolding the lowering once with the table as a variable, so a concrete program needs no
reduction of the whole assembled program to know its member.
-/

namespace LeanCodegen.EmitC.Program

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318

/--
For an emitted declaration `declaration` of the function section of a complete-program certificate
whose C definition `definition` lowers to `function` at every input string table, and the
identifier `identifier` of `definition`'s C name, the assembled program defines `identifier` as
the internal function `function`.
-/
theorem Certificate.function_mem
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtime : Resolve.RuntimeBoundary}
    {context : ToClight.Context} {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output resolved runtime context header main)
    {declaration : Decl .impure} {definition : Surface.FunctionDefinition}
    {identifier : Clight.Ident} {function : Clight.Function}
    (declarationMember : declaration ∈ resolved.internalized.declarations.toList)
    (emitted :
      Direct.emitFunctionDefinition (resolved.context runtime) declaration =
        .ok (some definition))
    (identifier_eq : context.identifier definition.name = some identifier)
    (lowering :
      (fun stringTable =>
          (ToClight.lowerFunction context definition stringTable).map
            ToClight.LoweredFunction.function) =
        fun _ => .ok function) :
    (identifier, .function (.internal function)) ∈ certificate.program.definitions := by
  obtain ⟨identifier', stringTable, lowered, identifier_eq', lowering', member⟩ :=
    certificate.emittedAssembledFunction_mem declarationMember emitted
  have identifier_eq'' : identifier' = identifier :=
    Option.some.inj (identifier_eq'.symm.trans identifier_eq)
  have function_eq : lowered.function = function := by
    have atTable := congrFun lowering stringTable
    simp only [lowering', Except.map] at atTable
    exact Except.ok.inj atTable
  rw [← identifier_eq'', ← function_eq]
  exact member

end LeanCodegen.EmitC.Program
