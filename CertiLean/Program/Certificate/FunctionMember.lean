/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Model
public import CertiLean.Program.Certificate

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

@[expose] public section

namespace CertiLean.EmitC.Program

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318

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
  exact (certificate.emittedAssembledFunction_mem declarationMember emitted).function_mem
    identifier_eq (congrFun lowering)

/-- A lowered internal function resolves to its exact body at offset zero, even if its
identifier is not public. -/
theorem assemble_internalFunction_resolution {context : ToClight.Context} {header : HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit} {strings : StringGlobalOrder lowered.stringGlobals}
    {main identifier : Clight.Ident} {program : Clight.ProgramInput} {function : Clight.Function}
    (member : (identifier, .function (.internal function)) ∈ lowered.definitions)
    (assembled : assemble context header lowered strings main = .ok program) :
    ∃ block,
      (Concrete.Global.ofProgram program).findSymbol identifier = some block ∧
      (Concrete.Global.ofProgram program).findFunction (.pointer block Concrete.Offset.zero) =
        some (.internal function) := by
  obtain ⟨block, name_eq, def_eq⟩ := Concrete.Global.ofDefinitions_member_resolution _ _
    (assemble_definitionNamesNodup _ _ _ _ _ _ assembled) _ _
    (assemble_loweredDefinition_mem _ _ _ _ _ _ member assembled)
  refine ⟨block, name_eq, ?_⟩
  change (Concrete.Global.ofProgram program).findDefinition block = _ at def_eq
  simp [Concrete.Global.Environment.findFunction, Concrete.Global.Environment.findFunctionPointer, def_eq]

/-- Assembly also preserves the visibility of a public lowered function. -/
theorem assemble_exportedFunction_resolution {context : ToClight.Context} {header : HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit} {strings : StringGlobalOrder lowered.stringGlobals}
    {main identifier : Clight.Ident} {program : Clight.ProgramInput} {function : Clight.Function}
    (exported : identifier ∈ lowered.publicNames)
    (member : (identifier, .function (.internal function)) ∈ lowered.definitions)
    (assembled : assemble context header lowered strings main = .ok program) :
    identifier ∈ program.publicNames ∧ ∃ block,
      (Concrete.Global.ofProgram program).findSymbol identifier = some block ∧
      (Concrete.Global.ofProgram program).findFunction (.pointer block Concrete.Offset.zero) =
        some (.internal function) :=
  ⟨assemble_loweredPublicName_mem exported assembled, assemble_internalFunction_resolution member assembled⟩

end CertiLean.EmitC.Program
