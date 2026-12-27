/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Check
public import CertiLean.Simulation.Concrete.Call.ImportLet

/-!
# The check of a call of a function of another module

The validator's side of the call `let` of `Call/ImportLet.lean`: a computable check of the
`let x := g arguments` of a generated function against an import target, the `EF_external`
declaration of `g` in the caller's program, and its soundness.

* `ImportTarget program externals`: a function `name` of another module, the identifier under
  which the caller's assembled program (with distinct definition names) has its `EF_external`
  declaration, at the external function and parameter types that `externals` maps `name` to and
  at a return type and calling convention. It is the import counterpart of the call table's
  `CallTarget` (`Body/Validate.lean`), whose member is an internal function.
* `ImportTarget.check target directContext caller P declaration next`: the value of the `let` is
  a full application of `target.name`, not a tail call; the target's identifier is not a
  parameter or variable of the caller; the arguments have the parameter types of the target and
  of every declaration of `P` named `target.name`; the `let`'s type emits to a Surface C type
  translating to the target's return type; the emitter's function table calls the name as an
  ordinary global whose designator has the target's function type and whose C name has the
  target's identifier; and a result of a declaration of `P` named `target.name` has the `let`'s
  type (`CallResultType.checkModule`).
* `ImportTarget.elim_check`: a passing check gives the `ImportCallLet` of the `let` with the
  typing premises of `LocatedRecursiveWith.importCallLet`, and
  `LocatedRecursiveWith.importCallLet_of_check` the simulation of the `let` from them.

The statements hold for every program, external map, caller and declaration list `P`, not one
example; `P` is the typing context of the call, for an import call the callee module's
declarations.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `ImportTarget program externals`: the function `name` of another module, which `program`
declares under `identifier` as the `EF_external` function `external` that `externals` maps
`name` to, at the parameter types `parameterTypes` of that map, in a program whose definition
names are distinct. -/
structure ImportTarget (program : CheckedProgram)
    (externals : Name → Option (Clight.ExternalFunction × List Clight.CType)) : Type where
  /-- The name of the imported declaration. -/
  name : Name
  /-- The identifier of its declaration in the program. -/
  identifier : Clight.Ident
  /-- The external function of the declaration. -/
  external : Clight.ExternalFunction
  /-- The parameter types of the declaration. -/
  parameterTypes : List Clight.CType
  /-- The return type of the declaration. -/
  resultType : Clight.CType
  /-- The calling convention of the declaration. -/
  convention : Clight.CallingConvention
  /-- `externals` maps the name to the external function and the parameter types. -/
  externalLookup : externals name = some (external, parameterTypes)
  /-- The program declares the external function under `identifier`. -/
  member :
    (identifier, .function (.external external parameterTypes resultType convention)) ∈
      program.input.definitions
  /-- The definition names of the assembled program are distinct. -/
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup

section ByteComparisons

attribute [local instance high] EmitC.Utf8.decEq EmitC.Utf8.Name.bytesBEq
attribute [-instance] String.instLinearOrderPackage

/-- The check of a `let` `declaration`, followed by `next`, of a call of the import target
`target` in the generated function `caller` with the emitter context `directContext`, at the
typing context `P`. The names are compared by the UTF-8 bytes of their components
(`EmitC.Utf8.Name.bytesBEq`), the C names by `EmitC.Utf8.decEq`, and the void parameter types
are recognized by the UTF-8 bytes of their names (`EmitC.Utf8.Expr.bytesIsVoid`), as in the call
table's checks. -/
def ImportTarget.check {program : CheckedProgram}
    {externals : Name → Option (Clight.ExternalFunction × List Clight.CType)}
    (target : ImportTarget program externals) (directContext : Direct.Context)
    (caller : Clight.Function) (P : List (Decl .impure)) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  match declaration.value with
  | .fap name arguments =>
      match Direct.ofImpureType? declaration.type with
      | some resultSurfaceType =>
          match ToClight.ofType LP64ClightContext.context resultSurfaceType with
          | .ok returnType =>
              match Direct.requireFunction directContext name with
              | .ok info =>
                  match info.callMode with
                  | .ordinary =>
                      target.name == name &&
                        !Direct.isTailCall directContext (.let declaration next) &&
                        decide
                          (target.identifier ∉
                            (caller.parameters ++ caller.variables).map Prod.fst) &&
                        CallArgumentTypes.check directContext arguments.toList
                          target.parameterTypes &&
                        clightTypeBEq returnType target.resultType &&
                        CallParameterTypes.checkModule directContext P name arguments.toList &&
                        decide (info.referenceMode = .ordinary) &&
                        info.signature.params.toList.all
                          (fun parameter => !EmitC.Utf8.Expr.bytesIsVoid parameter.type) &&
                        (match Direct.functionGlobal info with
                          | .ok (.global cName functionSurfaceType) =>
                              decide (cName = info.cName) &&
                                match ToClight.ofType LP64ClightContext.context
                                    functionSurfaceType with
                                | .ok functionType =>
                                    clightTypeBEq functionType
                                      (.function target.parameterTypes target.resultType
                                        target.convention)
                                | .error _ => false
                          | _ => false) &&
                        decide (LP64ClightContext.context.identifier info.cName =
                          some target.identifier) &&
                        info.signature.params.size == target.parameterTypes.length &&
                        !target.parameterTypes.isEmpty &&
                        CallResultType.checkModule P name declaration.type
                  | _ => false
              | .error _ => false
          | .error _ => false
      | none => false
  | _ => false

end ByteComparisons

/-- **`ImportTarget.check` is sound**: a passing check of the `let` `declaration` gives its
`ImportCallLet` at the target's name and parameter types, which is not a tail call, whose arguments have the
parameter types of every declaration of `P` with that name, and whose result has the `let`'s type
whenever a declaration of `P` with that name types it. -/
theorem ImportTarget.elim_check {program : CheckedProgram}
    {externals : Name → Option (Clight.ExternalFunction × List Clight.CType)}
    {target : ImportTarget program externals} {directContext : Direct.Context}
    {caller : Clight.Function} {P : List (Decl .impure)} {declaration : LetDecl .impure}
    {next : Code .impure} (checked : target.check directContext caller P declaration next = true)
    {motive : Prop}
    (sound :
      ∀ call : ImportCallLet program directContext caller externals declaration,
        call.name = target.name → call.parameterTypes = target.parameterTypes →
        Direct.isTailCall directContext (.let declaration next) = false →
        (∀ d ∈ P, d.name = call.name →
          CallParameterTypes directContext call.arguments.toList d.params.toList) →
        (∀ result, ModuleResultTyped P call.name result →
          GeneratedValueType result declaration.type) →
        motive) :
    motive := by
  unfold ImportTarget.check at checked
  rw [EmitC.Utf8.Name.bytesBEq_eq] at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i resultSurfaceType emitted
      split at checked
      · rename_i returnType translated
        split at checked
        · rename_i info required
          split at checked
          · rename_i mode
            simp only [Bool.and_eq_true, EmitC.Utf8.Expr.bytesIsVoid_eq] at checked
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨named, notTail⟩, absent⟩, argumentTypes⟩, returnTypes⟩,
              parameterTypes⟩, referenceMode⟩, present⟩, global⟩, resolution⟩, count⟩,
              nonempty⟩, resultType⟩ := checked
            have named : target.name = name := beq_iff_eq.mp named
            subst named
            split at global
            · rename_i cName functionSurfaceType globalEmission
              simp only [Bool.and_eq_true] at global
              obtain ⟨sameName, functionTypes⟩ := global
              split at functionTypes
              · rename_i functionType functionTranslation
                rw [EmitC.Utf8.decEq_eq] at sameName
                have sameName : cName = info.cName := of_decide_eq_true sameName
                subst sameName
                exact sound
                  { name := target.name
                    arguments := arguments
                    value_eq := valueShape
                    identifier := target.identifier
                    fundef := .external target.external target.parameterTypes
                      target.resultType target.convention
                    parameterTypes := target.parameterTypes
                    resultType := target.resultType
                    convention := target.convention
                    fundefTyped := rfl
                    member := target.member
                    definitionNamesNodup := target.definitionNamesNodup
                    identifierAbsent := of_decide_eq_true absent
                    argumentTypes := CallArgumentTypes.of_check _ _ argumentTypes
                    resultSurfaceType := resultSurfaceType
                    resultEmission := by
                      unfold Direct.ofImpureType
                      rw [emitted]
                    resultTranslation := by
                      rw [translated, eq_of_clightTypeBEq _ _ returnTypes]
                    info := info
                    infoRequired := required
                    callMode := mode
                    referenceMode := of_decide_eq_true referenceMode
                    parametersPresent := fun parameter member => by
                      simpa using List.all_eq_true.mp present parameter member
                    functionSurfaceType := functionSurfaceType
                    globalEmission := globalEmission
                    identifierResolution := of_decide_eq_true resolution
                    functionTypeTranslation := by
                      rw [functionTranslation, eq_of_clightTypeBEq _ _ functionTypes]
                    parameterCount := beq_iff_eq.mp count
                    parametersNonempty := by
                      intro empty
                      rw [empty] at nonempty
                      cases nonempty
                    external := target.external
                    fundef_eq := rfl
                    externalLookup := target.externalLookup }
                  rfl rfl (by simpa using notTail) (CallParameterTypes.of_checkModule parameterTypes)
                  (CallResultType.of_checkModule resultType)
              · cases functionTypes
            · cases global
          · cases checked
        · cases checked
      · cases checked
    · cases checked
  · cases checked

namespace LocatedRecursiveWith

/-- **The call `let` of a function of another module, from its check**: when the `let` of
`lowered.function` passes `ImportTarget.check` at the typing context `P`, every recursive
simulation of its continuation extends to the `let` under `ImportCallsRefine … P externals
primitives.call`, given the setups of its arguments at the target's parameter types
(`LocatedRecursiveWith.importCallLet` at `ImportTarget.elim_check`). -/
theorem importCallLet_of_check
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {P : List (Decl .impure)}
    {externals : Name → Option (Clight.ExternalFunction × List Clight.CType)}
    (calls : ImportCallsRefine program runtime projectionIds P externals primitives.call)
    {target : ImportTarget program externals}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (checked : target.check directContext lowered.function P declaration next = true)
    (argumentsSetup :
      ∀ arguments, declaration.value = .fap target.name arguments →
        CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
          arguments.toList target.parameterTypes)
    (preserves : LetPreservesWith invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next) clightTail root :=
  ImportTarget.elim_check checked fun call named parameters notTail parameterTypes resultTyped =>
    importCallLet calls call notTail parameterTypes
      (by
        rw [parameters]
        exact argumentsSetup call.arguments (named ▸ call.value_eq))
      (fun _ _ _ result _ typed => resultTyped result typed) preserves nextRecursive

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
