/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Check
public import CertiLean.Simulation.Concrete.Body.RunValidate

/-!
# The call check of a covered body at an emitter context and a generated function

The call check of a call table for the covered checks, at any emitter context and generated
function, so that bodies emitted by every callee form (a `GeneratedCallee`, and a `JoinedCallee`,
whose body has join points) can call the members of their module. `BodyModule.coveredCall`
(`Body/Covered/Call.lean`) is this check at the generated function of a `GeneratedCallee`:

* `BodyModule.coveredCallAt profile module P directContext caller costs`: a call `let y := f xs`
  in the generated function `caller` under the emitter context `directContext` is accepted when `f`
  is an ordinary declaration of `P`, the arguments `xs` are locals, the call is not a self tail
  call and `BodyModule.checkCallAt` accepts it at the first target of `module` named `f`; it
  returns the borrow flags of the parameters of the declaration `f` of `P`, the locals `xs` and the
  cost `costs f`. The names are compared by their UTF-8 bytes (`Utf8.Name.bytesEq`).
* `BodyModule.coveredCallAt_sound`: every call it accepts is a non-tail `CallLet` over the
  functions of the call table of a declaration of `P` with its name, on the locals it returns,
  with that declaration's parameter types, result type, borrow flags and cost, for all programs.
* `BodyModule.coveredCallsCheckedAt`: for every call table whose functions are among the functions
  of the signatures `signatures` (`covers`), where every declaration of `P` with the name of a
  signature is the declaration of its callee (`declaration_eq`) and every signature has the cost
  that `costs` gives its name (`costs_eq`), the call check is `CoveredCallsChecked` at
  `directContext`, `caller` and `signatures`, for all programs.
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

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
  {functions : Name → Option Clight.Function}

/-- The call check of the call table `module` in the generated function `caller` under the
emitter context `directContext`, for the module `P`: a `let` of a full application `f xs`, where the
declaration `f` of `P` resolves to an ordinary call, the arguments `xs` are the locals `ids`, the
call is not a self tail call and `BodyModule.checkCallAt` accepts it at the first target named `f`,
gives the borrow flags of the parameters of `f`, `ids` and the cost `costs f`. -/
def BodyModule.coveredCallAt
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (costs : Name → Nat)
    (declaration : LetDecl .impure) (next : Code .impure) :
    Option (List Bool × List FVarId × Nat) :=
  match declaration.value with
  | .fap name arguments =>
      match P.find? fun d => Utf8.Name.bytesEq d.name name with
      | some d =>
          match OwnedLocals.ofArguments arguments.toList with
          | some ids =>
              match Direct.requireFunction directContext name with
              | .ok info =>
                  match module.targets.findIdx? fun target =>
                      Utf8.Name.bytesEq target.name name with
                  | some index =>
                      if (match info.callMode with
                          | .ordinary => true
                          | _ => false) &&
                          !Direct.isTailCall directContext (.let declaration next) &&
                          module.checkCallAt profile P directContext caller index declaration
                            next &&
                          (Direct.isObjectType d.type ||
                            scalarLocal directContext declaration.fvarId) then
                        some (d.params.toList.map (·.borrow), ids, costs name)
                      else none
                  | none => none
              | .error _ => none
          | none => none
      | none => none
  | _ => none

/-- **A call `let` that `BodyModule.coveredCallAt` accepts, for all programs.** Every call `let`
that `BodyModule.coveredCallAt` accepts in `caller` under `directContext` is a non-tail `CallLet`
over the functions of the call table, on the locals it returns, of a declaration `d` of `P` with
its name, with the parameter types and the result type of `d` (`BodyModule.checkCallAt_elim`,
`CallParameterTypes.of_checkModule`, `CallResultType.of_checkModule`), where `d` has the borrow
flags it returns and `costs` gives its name the cost it returns; a scalar result is a scalar
local. -/
theorem BodyModule.coveredCallAt_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {directContext : Direct.Context} {caller : Clight.Function} {costs : Name → Nat}
    {declaration : LetDecl .impure} {next : Code .impure} {flags : List Bool}
    {ids : List FVarId} {cost : Nat}
    (found :
      module.coveredCallAt profile P directContext caller costs declaration next =
        some (flags, ids, cost)) :
    ∃ (callLet : CallLet program directContext caller functions declaration)
      (d : Decl .impure),
      d ∈ P ∧ d.name = callLet.name ∧
        Direct.isTailCall directContext (.let declaration next) = false ∧
        callLet.arguments.toList = ids.map (fun id => (.fvar id : Arg .impure)) ∧
        CallParameterTypes directContext callLet.arguments.toList d.params.toList ∧
        (∀ result, GeneratedValueType result d.type →
          GeneratedValueType result declaration.type) ∧
        d.params.toList.map (·.borrow) = flags ∧ costs callLet.name = cost ∧
        (Direct.isObjectType d.type = false → ScalarLocal directContext declaration.fvarId) := by
  unfold BodyModule.coveredCallAt at found
  split at found
  · rename_i name arguments valueShape
    split at found
    · rename_i d declarationFound
      have member : d ∈ P := List.mem_of_find?_eq_some declarationFound
      have named : d.name = name := by
        have equal := List.find?_some declarationFound
        exact Utf8.Name.bytesEq_iff.mp equal
      split at found
      · rename_i ids' idsFound
        split at found
        · rename_i info required
          split at found
          · rename_i index _
            split at found
            · rename_i ordinary
              obtain ⟨⟨⟨notTail, checked⟩, resultScalar⟩, flags_eq, ids_eq, cost_eq⟩ :
                  ((Direct.isTailCall directContext (.let declaration next) = false ∧
                      module.checkCallAt profile P directContext caller index declaration
                        next = true) ∧
                    (Direct.isObjectType d.type = true ∨
                      scalarLocal directContext declaration.fvarId = true)) ∧
                    d.params.toList.map (·.borrow) = flags ∧ ids' = ids ∧ costs name = cost := by
                simpa using found
              subst flags_eq ids_eq cost_eq
              refine BodyModule.checkCallAt_elim checked ?_ ?_
              · intro call parametersChecked _ resultChecked
                obtain ⟨name_eq, arguments_eq⟩ :=
                  LetValue.fap.inj (call.value_eq.symm.trans valueShape)
                refine ⟨call, d, member, named.trans name_eq.symm, notTail, ?_,
                  CallParameterTypes.of_checkModule parametersChecked _ member
                    (named.trans name_eq.symm),
                  fun result typed => CallResultType.of_checkModule resultChecked result
                    fun _ => ⟨_, member, named.trans name_eq.symm, typed⟩, rfl,
                  congrArg costs name_eq,
                  fun objectResult => scalarLocal_sound (resultScalar.resolve_left
                    fun objectType => by rw [objectResult] at objectType; cases objectType)⟩
                show call.arguments.toList = _
                rw [arguments_eq]
                exact OwnedLocals.eq_of_ofArguments idsFound
              · intro call _ _ _ _
                obtain ⟨name_eq, -⟩ := LetValue.fap.inj (call.value_eq.symm.trans valueShape)
                have same := call.infoRequired
                rw [name_eq, required] at same
                injection same with same
                subst same
                rw [call.callMode] at ordinary
                cases ordinary
            all_goals simp at found
          · cases found
        · cases found
      · cases found
    · cases found
  · cases found

/-- **The call check of a call table at any emitter context and generated function is
`CoveredCallsChecked`, for all programs.** For a call table `module` whose functions are functions
of the signatures `signatures` (`covers`), and a module `P` whose declarations with the name of a
signature are the declarations of its callee (`declaration_eq`), and costs `costs` of the signatures
(`costs_eq`), every call `let` that `BodyModule.coveredCallAt` accepts in `caller` under
`directContext` is a non-tail `CallLet` of a signature, on the locals it returns, with the parameter
types and the result type of the callee, whose parameters have the borrow flags it returns and
whose signature has the cost it returns (`BodyModule.coveredCallAt_sound`). -/
theorem BodyModule.coveredCallsCheckedAt
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {costs : Name → Nat}
    (covers : ∀ name function, functions name = some function →
      CountedSignature.functions signatures name = some function)
    (declaration_eq : ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (costs_eq : ∀ name signature, signatures name = some signature →
      signature.cost = costs name) :
    CoveredCallsChecked directContext caller signatures
      (module.coveredCallAt profile P directContext caller costs) := by
  intro declaration next flags ids cost found
  obtain ⟨call, d, member, named, notTail, arguments_eq, parameterTypes, resultTyped, flags_eq,
    cost_eq, scalar⟩ := BodyModule.coveredCallAt_sound found
  have lookup := covers _ _ call.functionLookup
  have found := lookup
  simp only [CountedSignature.functions, Option.map_eq_some_iff] at found
  obtain ⟨signature, signature_eq, -⟩ := found
  obtain rfl := declaration_eq call.name signature signature_eq d member named
  exact ⟨{ call with functionLookup := lookup }, signature, notTail, signature_eq, arguments_eq,
    parameterTypes, resultTyped, flags_eq, (costs_eq _ _ signature_eq).trans cost_eq, scalar⟩

end CertiLean.CompCert.V318.Concrete.Runtime
