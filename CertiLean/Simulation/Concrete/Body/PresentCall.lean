/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Table

/-!
# The check of an ordinary call with void parameters

The emitter passes to an ordinary call of a global only the arguments at the parameters that are
not void (`nonvoidEntries`): the world token of `BaseIO`, an erased argument, is left out.
`BodyModule.checkPresentCallUsing` is the Boolean check, evaluated by the kernel, of a `let` of such a
call of a target of the call table, for every callee with or without void parameters: the
arguments that the C function takes have its parameter types and pass the test `accept`, every
argument emits, every argument has the parameter type of each declaration of the module with the
callee's name, and each of these declarations has the void parameters of the emitter's function
table entry. `BodyModule.checkPresentCallUsing_elim` is its soundness: the `let` is an
`OrdinaryCallLet` whose function definition is the internal function of the target, with these
facts, which are the premises of the `let` call route at the void parameters
(`OrdinaryCallLet.lowering_setup`, `CallsRefineWith.presentCalls`). The test `accept` is the one
about erased arguments, which are `lean_box(0)` in C: `BodyModule.checkPresentCallAt` takes variables
only, and the counted route also erased arguments when the program has the header of `lean_box`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

section

variable {program : CheckedProgram} {functions : Name → Option Clight.Function}

section ByteComparisons

attribute [local instance high] EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/-- The checks of an ordinary call of a target with void parameters beyond those of
`BodyModule.checkPresentCallUsing`: the reference mode, the global designator and its type, the
identifier of the C name, one argument per parameter of `info`, a parameter, the result type of
the declarations of `P` and the emission of every argument. The C names are compared by `decide`
of their equality with the instance `EmitC.Utf8.decEq`, as in `CallTarget.checkOrdinary`. -/
def CallTarget.checkPresentOrdinary (target : CallTarget program functions)
    (P : List (Decl .impure)) (directContext : Direct.Context) (name : Name)
    (arguments : Array (Arg .impure)) (type : Expr) (info : Direct.FunctionInfo) : Bool :=
  decide (info.referenceMode = .ordinary) &&
    (match Direct.functionGlobal info with
      | .ok (.global cName functionSurfaceType) =>
          decide (cName = info.cName) &&
            match ToClight.ofType LP64ClightContext.context functionSurfaceType with
            | .ok functionType =>
                clightTypeBEq functionType (ClightSemantics.functionType target.function)
            | .error _ => false
      | _ => false) &&
    decide (LP64ClightContext.context.identifier info.cName = some target.identifier) &&
    info.signature.params.size == arguments.size &&
    !info.signature.params.isEmpty &&
    CallResultType.checkModule P name type &&
    match arguments.toList.mapM (Direct.emitArg directContext) with
    | .ok _ => true
    | .error _ => false

end ByteComparisons

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- The check of a `let` of an ordinary call of the target `index` of the call table, followed by
`next`, in the function `caller` under the emitter context `directContext`, at the arguments that
the C function takes: the value is the full application of the target's name, and the `let` is
not a self tail call; the target's identifier is not a parameter or variable of the caller; the
arguments at the parameters of the emitter's function table entry that are not void have the
parameter types of the target's function and pass the test `accept`; every argument has the
parameter type of every declaration of `P` with that name, each of which has the void parameters of
the entry; the `let`'s type emits to a Surface C type translating to the function's return type; and
the entry calls the name as an ordinary global (`CallTarget.checkPresentOrdinary`). The client
justifies the setup of the arguments that `accept` lets pass. The names are compared by the
UTF-8 bytes of their components (`EmitC.Utf8.Name.bytesBEq`) and the void parameter types are
recognized by the UTF-8 bytes of their names (`EmitC.Utf8.Expr.bytesIsVoid`). -/
def BodyModule.checkPresentCallUsing (accept : List (Arg .impure) → Bool)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (index : Nat)
    (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match module.targets[index]? with
      | some target =>
          match Direct.ofImpureType? declaration.type with
          | some resultSurfaceType =>
              match ToClight.ofType LP64ClightContext.context resultSurfaceType with
              | .ok returnType =>
                  match Direct.requireFunction directContext name with
                  | .ok info =>
                      target.name == name &&
                        !Direct.isTailCall directContext (.let declaration next) &&
                        decide
                          (target.identifier ∉
                            (caller.parameters ++ caller.variables).map Prod.fst) &&
                        CallArgumentTypes.check directContext
                          (presentEntries (fun parameter => EmitC.Utf8.Expr.bytesIsVoid parameter.type)
                            info.signature.params.toList arguments.toList)
                          (target.function.parameters.map Prod.snd) &&
                        clightTypeBEq returnType target.function.returnType &&
                        CallParameterTypes.checkModule directContext P name arguments.toList &&
                        accept
                          (presentEntries (fun parameter => EmitC.Utf8.Expr.bytesIsVoid parameter.type)
                            info.signature.params.toList arguments.toList) &&
                        (namedDeclarations P name).all (fun d =>
                          decide
                            (d.params.toList.map
                                (fun parameter => EmitC.Utf8.Expr.bytesIsVoid parameter.type) =
                              info.signature.params.toList.map
                                fun parameter => EmitC.Utf8.Expr.bytesIsVoid parameter.type)) &&
                        match info.callMode with
                        | .ordinary =>
                            target.checkPresentOrdinary P directContext name arguments
                              declaration.type info
                        | _ => false
                  | .error _ => false
              | .error _ => false
          | none => false
      | none => false
  | _ => false

/-- `BodyModule.checkPresentCallUsing` at variables: every argument that the C function takes is one. -/
def BodyModule.checkPresentCallAt (module : BodyModule program functions)
    (P : List (Decl .impure)) (directContext : Direct.Context) (caller : Clight.Function)
    (index : Nat) (declaration : LetDecl .impure) (next : Code .impure) : Bool :=
  module.checkPresentCallUsing (·.all isVariableArgument) P directContext caller index declaration next

end ByteComparisons

/-- **The facts of a checked ordinary call at the arguments that the C function takes.** A `let`
of a call that passes `BodyModule.checkPresentCallUsing` in the function `caller` under the emitter
context `directContext` is an `OrdinaryCallLet` whose function definition is the internal function
`function` that `functions` maps its name to, not a self tail call, with arguments of the
parameter types of the declarations of `P` with its name, those at the parameters that are not
void passing the test `accept`, the void parameters of these declarations, at least one of them, and
their result type: every `motive` that follows from these holds. -/
theorem BodyModule.checkPresentCallUsing_elim {accept : List (Arg .impure) → Bool}
    {P : List (Decl .impure)} {module : BodyModule program functions} {index : Nat}
    {directContext : Direct.Context} {caller : Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {motive : Prop}
    (checked :
      module.checkPresentCallUsing accept P directContext caller index declaration next = true)
    (present :
      ∀ (call : OrdinaryCallLet program directContext caller declaration)
        (function : Clight.Function),
        functions call.name = some function →
          call.fundef = .internal function →
          Direct.isTailCall directContext (.let declaration next) = false →
          CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
              true →
          accept (nonvoidEntries call.parameters call.arguments.toList) = true →
          (∃ d ∈ P, d.name = call.name) →
          (∀ d ∈ P, d.name = call.name →
            d.params.toList.map (fun parameter => parameter.type.isVoid) =
              call.parameters.map fun parameter => parameter.type.isVoid) →
          CallResultType.checkModule P call.name declaration.type = true → motive) :
    motive := by
  unfold BodyModule.checkPresentCallUsing at checked
  simp only [namedDeclarations_eq, filterDeclarations, List.all_filter] at checked
  rw [EmitC.Utf8.Name.bytesBEq_eq, EmitC.Utf8.Expr.bytesIsVoid_eq] at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i target _
      split at checked
      · rename_i resultSurfaceType emitted
        split at checked
        · rename_i returnType translated
          split at checked
          · rename_i info required
            simp only [Bool.and_eq_true] at checked
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨named, notTail⟩, absent⟩, argumentTypes⟩, returnTypes⟩,
              parameterTypes⟩, accepted⟩, mask⟩, modeChecked⟩ := checked
            have named : target.name = name := beq_iff_eq.mp named
            have notTail : Direct.isTailCall directContext (.let declaration next) = false := by
              simpa using notTail
            have mask :
                ∀ d ∈ P, d.name = name →
                  d.params.toList.map (fun parameter => parameter.type.isVoid) =
                    info.signature.params.toList.map fun parameter => parameter.type.isVoid := by
              intro d member sameName
              have entry := List.all_eq_true.mp mask d member
              rw [sameName, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
                at entry
              exact entry
            have resultEmission : Direct.ofImpureType declaration.type = .ok resultSurfaceType := by
              unfold Direct.ofImpureType
              rw [emitted]
            have resultTranslation :
                ToClight.ofType LP64ClightContext.context resultSurfaceType =
                  .ok target.function.returnType := by
              rw [translated, eq_of_clightTypeBEq _ _ returnTypes]
            have functionLookup : functions name = some target.function := by
              rw [← named]
              exact target.functionLookup
            split at modeChecked
            · rename_i mode
              unfold CallTarget.checkPresentOrdinary at modeChecked
              simp only [Bool.and_eq_true] at modeChecked
              obtain ⟨⟨⟨⟨⟨⟨referenceMode, global⟩, resolution⟩, count⟩, nonempty⟩,
                resultType⟩, emission⟩ := modeChecked
              have declared : ∃ d ∈ P, d.name = name := by
                have checkedType := resultType
                rw [CallResultType.checkModule_eq, EmitC.Utf8.Name.bytesBEq_eq, Bool.and_eq_true,
                  Bool.and_eq_true, List.any_eq_true] at checkedType
                obtain ⟨⟨_, d, member, sameName⟩, _⟩ := checkedType
                exact ⟨d, member, beq_iff_eq.mp sameName⟩
              split at global
              · rename_i cName functionSurfaceType globalEmission
                simp only [Bool.and_eq_true] at global
                obtain ⟨sameName, functionTypes⟩ := global
                split at functionTypes
                · rename_i functionType functionTranslation
                  rw [EmitC.Utf8.decEq_eq] at sameName
                  have sameName : cName = info.cName := of_decide_eq_true sameName
                  subst sameName
                  split at emission
                  · rename_i surfaceArguments argumentsEmission
                    exact present
                      { name := name
                        arguments := arguments
                        value_eq := valueShape
                        parameters := info.signature.params.toList
                        identifier := target.identifier
                        fundef := .internal target.function
                        parameterTypes := target.function.parameters.map Prod.snd
                        resultType := target.function.returnType
                        convention := target.function.callingConvention
                        fundefTyped := rfl
                        member := target.member
                        definitionNamesNodup := target.definitionNamesNodup
                        identifierAbsent := of_decide_eq_true absent
                        argumentTypes := CallArgumentTypes.of_check _ _ argumentTypes
                        resultSurfaceType := resultSurfaceType
                        resultEmission := resultEmission
                        resultTranslation := resultTranslation
                        info := info
                        infoRequired := required
                        callMode := mode
                        referenceMode := of_decide_eq_true referenceMode
                        parameters_eq := rfl
                        parametersNonempty := by
                          intro empty
                          have size : info.signature.params.size = 0 := by
                            simpa using congrArg List.length empty
                          simp [Array.isEmpty, size] at nonempty
                        surfaceArguments := surfaceArguments
                        argumentsEmission := argumentsEmission
                        functionSurfaceType := functionSurfaceType
                        globalEmission := globalEmission
                        identifierResolution := of_decide_eq_true resolution
                        functionTypeTranslation := by
                          show ToClight.ofType LP64ClightContext.context functionSurfaceType =
                            .ok (ClightSemantics.functionType target.function)
                          rw [functionTranslation, eq_of_clightTypeBEq _ _ functionTypes]
                        parameterCount := beq_iff_eq.mp count }
                      target.function functionLookup rfl notTail parameterTypes accepted
                      declared mask resultType
                  · cases emission
                · cases functionTypes
              · cases global
            · cases modeChecked
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

/-- `BodyModule.checkPresentCallUsing_elim` at variables: the arguments of the call at the parameters
that are not void are none of them erased. -/
theorem BodyModule.checkPresentCallAt_elim {P : List (Decl .impure)}
    {module : BodyModule program functions} {index : Nat}
    {directContext : Direct.Context} {caller : Clight.Function}
    {declaration : LetDecl .impure} {next : Code .impure} {motive : Prop}
    (checked : module.checkPresentCallAt P directContext caller index declaration next = true)
    (present :
      ∀ (call : OrdinaryCallLet program directContext caller declaration)
        (function : Clight.Function),
        functions call.name = some function →
          call.fundef = .internal function →
          Direct.isTailCall directContext (.let declaration next) = false →
          CallParameterTypes.checkModule directContext P call.name call.arguments.toList =
              true →
          (∀ argument ∈ nonvoidEntries call.parameters call.arguments.toList,
            argument ≠ .erased) →
          (∃ d ∈ P, d.name = call.name) →
          (∀ d ∈ P, d.name = call.name →
            d.params.toList.map (fun parameter => parameter.type.isVoid) =
              call.parameters.map fun parameter => parameter.type.isVoid) →
          CallResultType.checkModule P call.name declaration.type = true → motive) :
    motive :=
  BodyModule.checkPresentCallUsing_elim (accept := (·.all isVariableArgument)) checked
    fun call function found internal notTail parameterTypes accepted =>
      present call function found internal notTail parameterTypes fun argument member erased => by
        subst erased
        exact Bool.false_ne_true (List.all_eq_true.mp accepted _ member)

end

end CertiLean.CompCert.V318.Concrete.Runtime
