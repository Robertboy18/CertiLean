/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.CoveredModule
import CertiLean.Simulation.Concrete.Body.CoveredCases

/-!
# The covered claim of a call-free body that begins with object `cases`

* `CoveredCasesEntryRefines`: the claim of the covered route for a declaration whose body begins
  with object `cases` (claim level 1): the conclusion of `CoveredEntryRefines` at the generated
  function and a cost, for arguments placed by a heap image whose boxed scalars are below
  `2 ^ 32`, which the object `cases` read as constructor tags.
* `Closing.Input.coveredCasesEntryRefines`: for an input evaluated with the inline-closure header
  and a generated callee of it whose body passes `checkCoveredCases` with no calls on its owned
  parameters, at its parameters, within a budget, the declaration of the input has the claim in
  the module of that one declaration, at the budget.
* `Closing.Input.coveredCasesModuleRefines`: the same for a callee in a covered module whose body
  calls the members of the module through a `CoveredCallsChecked` call check
  (`CoveredModule.casesReturning_of_imageArguments`); the call-free claim is its case at the
  module of one declaration with no signatures.
* `Closing.Input.coveredCasesMembersRefines`: the claim for an input whose body begins with object
  `cases` and calls the members of a module of inputs whose bodies pass the covered check.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (ImageUnshared)

/-- **The claim of the covered route for a body that begins with object `cases` (claim level
1).** For the declaration `declaration` of the module `P` over `primitives`, the generated
function `function` of `program` and `runtime` and the cost `cost`: for arguments placed by a
heap image (`ImageArguments`) of the parameter types, whose boxed scalars are below `2 ^ 32`,
as are those among the object fields of the image, whose owned arguments share no object with each other or with the object fields of the image
(`ImageUnshared`), cast to the parameter types of `function` in the memory built from
`initialMemory`, and every headroom with `1 + (headroom + cost) < 2 ^ 31`, some world carries the
`HeapBoundary` of the source state of the image in the placed memory, and every closed call of
`P` of the name of `declaration` on the source arguments from that state is matched, at every
call continuation, by the call of `function`: it steps to a state that returns a value related
to the source result in a world extending the first. -/
def CoveredCasesEntryRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (declaration : Decl .impure) (function : Clight.Function)
    (cost : Nat) : Prop :=
  ∀ (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat},
    1 + (headroom + cost) < 2 ^ 31 →
    ParametersTyped declaration.params.toList inputs.sources →
    (∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size) →
    (∀ object ∈ inputs.image, ∀ payload,
      ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size) →
    ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
          inputs.values) →
    ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (function.parameters.map Prod.snd) (inputs.targets initialMemory) →
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal function) (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue

section Cons

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- A covered module stays covered at the same signatures with one more declaration `d` in front
whose name no signature maps (`fresh`). -/
theorem CoveredModule.cons {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures) (d : Decl .impure)
    (fresh : ∀ name signature, signatures name = some signature → d.name ≠ name) :
    CoveredModule projectionIds primitives (d :: P) signatures where
  input_eq := module.input_eq
  declaration_eq name signature some_eq d' mem named := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact absurd named (fresh name signature some_eq)
    · exact module.declaration_eq name signature some_eq d' mem named
  primitive := module.primitive
  distinct := module.distinct
  ready := module.ready

end Cons

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing.Input

/--
**A body that begins with object `cases` and calls covered members has the covered claim, for
all programs.** For an input evaluated with the inline-closure header (`inline`), a module `P`
whose names are distinct (`nodup`), covered at the signatures `signatures` (`CoveredModule`, over
the primitives with the partial applications at the arities of `P`), and a generated callee with
the base context of the input whose declaration is in `P` (`mem`), whose body passes
`checkCoveredCases` with a call check `call` that is `CoveredCallsChecked` at `signatures`
(`calls`), at its owned parameters, within `budget` (`checked`), whose name no modeled extern takes
(`notExtern`) and whose parameter names are distinct (`distinct`): the declaration of the callee
has the claim `CoveredCasesEntryRefines` at its generated function and cost `budget` in `P`. The
object-tag layer is `ObjectTagLayer.header`; the facts of the check are those of
`BodyProfile.header` (`BodyProfile.facts_of_covered`); `checkCoveredCases_sound` and
`CoveredModule.casesReturning_of_imageArguments` give the claim.
-/
theorem coveredCasesModuleRefines (input : Input) (inline : input.inlineClosure = true)
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature input.programCertificate
      (input.headerProgram inline) (input.headerRuntime inline))}
    (module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P signatures)
    (nodup : (P.map (·.name)).Nodup)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (mem : callee.declaration ∈ P)
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call)
    {fuel budget : Nat}
    (checked :
      checkCoveredCases callee.directContext call budget
        (CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId)))
        (callee.declaration.params.toList.map (·.fvarId)) fuel callee.code = true)
    (notExtern : callee.declaration.name ∉ Source.primNames)
    (distinct : (callee.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredCasesEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) P callee.declaration
      callee.lowered.function budget := by
  obtain ⟨includes, decrementRefinement, ⟨incrementHeader⟩, ⟨decrementHeader⟩, lets, literals,
      constructors⟩ :=
    BodyProfile.facts_of_covered
      (BodyProfile.header_covered input.programCertificate [] (input.inlineHeader_build_eq inline)
        (GlobalInfo.ofDecls P))
  have directContext_eq :
      callee.directContext = {
        input.resolved.context input.runtime with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params } := by
    rw [callee.context_eq, baseContext_eq]
  intro inputs initialMemory headroom room typed fits fieldsFit unshared casted
  exact module.casesReturning_of_imageArguments callee baseContext_eq
    (ObjectTagLayer.header input.programCertificate [] (input.inlineHeader_build_eq inline)
      (DataRuntimeIncludes.dataRuntime _ _ _).isScalar)
    (fun _ member named => Source.eq_of_mem_of_name_eq nodup member mem named)
    (fun _ _ _ _ call => notExtern (Source.Model.Prim.mem_primNames call)) distinct
    (fun frame headroom =>
      checkCoveredCases_sound (frame := frame) includes decrementRefinement incrementHeader
        decrementHeader lets ⟨⟨_, directContext_eq⟩, literals⟩ constructors calls headroom
        callee.returnTypesReady checked)
    inputs initialMemory room typed fits fieldsFit unshared casted

/--
**A call-free body that begins with object `cases` has the covered claim, for all programs.**
For an input evaluated with the inline-closure header (`inline`) and a generated callee with its
declaration, the base context of the input and its function, whose body passes
`checkCoveredCases` with the call check that accepts no call on its owned parameters, at its
parameters, within `budget` (`checked`), whose name no modeled extern takes (`notExtern`) and
whose parameter names are distinct (`distinct`): the declaration of the input has the claim
`CoveredCasesEntryRefines` at its function and cost `budget` in the module of that one
declaration. `coveredCasesModuleRefines` at the module of that one declaration with no
signatures, which is covered, and the call check `CoveredCallsChecked.none`.
-/
theorem coveredCasesEntryRefines (input : Input) (inline : input.inlineClosure = true)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (declaration_eq : callee.declaration = input.declaration)
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (function_eq : callee.lowered.function = input.function) {fuel budget : Nat}
    (checked :
      checkCoveredCases callee.directContext (fun _ _ => none) budget
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId)))
        (input.declaration.params.toList.map (·.fvarId)) fuel callee.code = true)
    (notExtern : input.declaration.name ∉ Source.primNames)
    (distinct : (input.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredCasesEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
      [input.declaration] input.declaration input.function budget := by
  rw [← declaration_eq] at checked notExtern distinct ⊢
  rw [← function_eq]
  have module :
      CoveredModule Program.GeneratedMainInlineHeader.identifiers.projection
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [callee.declaration]))
        [callee.declaration]
        (fun _ => none : Name → Option (CountedSignature input.programCertificate
          (input.headerProgram inline) (input.headerRuntime inline))) :=
    { input_eq := Program.Certificate.lp64_headerCheckedProgram_input input.programCertificate []
        (input.inlineHeader_build_eq inline)
      declaration_eq := fun _ _ none_eq => by cases none_eq
      primitive := fun _ _ _ _ _ _ => rfl
      distinct := fun _ _ none_eq => by cases none_eq
      ready := fun _ _ none_eq => by cases none_eq }
  exact input.coveredCasesModuleRefines inline module (by simp) callee
    baseContext_eq (List.mem_singleton_self _) CoveredCallsChecked.none checked notExtern distinct

/--
**A body that begins with object `cases` and calls the members of a module of inputs whose bodies
pass the covered check has the covered claim, for all programs.** For an input evaluated with the
inline-closure header (`inline`), members `members` at the premises of `exists_coveredModule`
(over the primitives with the partial applications at the arities of the input and the members),
and a generated callee with the declaration of the input, the base context of the input and its
function, whose body passes `checkCoveredCases` with the call check of the call table `module` over
the members' declarations, at its owned parameters, within `budget` (`checked`): when no
declaration of the input and the members is named by a modeled extern (`notExtern`), their names
are distinct (`nodup`) and the parameter names of each are distinct (`distinct`), the declaration
of the input has the claim `CoveredCasesEntryRefines` at its function and cost `budget` in the
module of the input's and the members' declarations. The members' covered signatures
(`CoveredModule.exists_of_header`) map no other name, so the module with the input in front is
covered (`CoveredModule.cons`) and the call check is `CoveredCallsChecked`
(`BodyModule.coveredCallsChecked`); `coveredCasesModuleRefines` gives the claim.
-/
theorem coveredCasesMembersRefines (input : Input) (inline : input.inlineClosure = true)
    {members : List Input}
    (callProfile : BodyProfile (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration))))
    (module : BodyModule (input.headerProgram inline) (moduleFunctions members))
    (costs : Name → Nat)
    (callees : ∀ member ∈ members, ∃ callee : GeneratedCallee (input.headerProgram inline)
        (input.headerRuntime inline),
      callee.declaration = member.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        moduleFunctions members member.declaration.name = some callee.lowered.function ∧
        ∃ fuel budget, budget ≤ costs member.declaration.name ∧
          checkCoveredBody callee.directContext
            (module.coveredCall callProfile (members.map Input.declaration) callee costs)
            fuel budget (CertiLean.Runtime.ownedArguments
              (member.declaration.params.toList.map (·.borrow))
              (member.declaration.params.toList.map (·.fvarId))) callee.code = true)
    (callee : GeneratedCallee (input.headerProgram inline) (input.headerRuntime inline))
    (declaration_eq : callee.declaration = input.declaration)
    (baseContext_eq : callee.baseContext = input.resolved.context input.runtime)
    (function_eq : callee.lowered.function = input.function) {fuel budget : Nat}
    (checked :
      checkCoveredCases callee.directContext
        (module.coveredCall callProfile (members.map Input.declaration) callee costs) budget
        (CertiLean.Runtime.ownedArguments (input.declaration.params.toList.map (·.borrow))
          (input.declaration.params.toList.map (·.fvarId)))
        (input.declaration.params.toList.map (·.fvarId)) fuel callee.code = true)
    (notExtern : ∀ member ∈ input :: members, member.declaration.name ∉ Source.primNames)
    (nodup : ((input :: members).map (·.declaration.name)).Nodup)
    (distinct : ∀ member ∈ input :: members,
      (member.declaration.params.toList.map (·.fvarId.name)).Nodup) :
    CoveredCasesEntryRefines (input.headerProgram inline) (input.headerRuntime inline)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (Source.Model.prims.withPartialApply
        (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)))
      (input.declaration :: members.map Input.declaration) input.declaration input.function
      budget := by
  obtain ⟨signatures, covered, named, onlyMembers⟩ := CoveredModule.exists_of_header
    (P := members.map Input.declaration) input.programCertificate []
    (input.inlineHeader_build_eq inline)
    (GlobalInfo.ofDecls (input.declaration :: members.map Input.declaration)) callProfile module
    costs
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact callees member inMembers)
    (by rw [List.map_map]; exact (List.nodup_cons.mp nodup).2)
    (fun _ _ lookup => moduleFunctions_mapped lookup)
    (fun _ _ _ _ _ call d mem same => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact notExtern member (List.mem_cons_of_mem _ inMembers)
        (same ▸ Source.Model.Prim.mem_primNames call))
    (fun d mem => by
      obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
      exact distinct member (List.mem_cons_of_mem _ inMembers))
  have fresh : ∀ name signature, signatures name = some signature →
      input.declaration.name ≠ name := by
    intro name signature some_eq same
    obtain ⟨⟨d, mem, d_named⟩, -⟩ := onlyMembers name signature some_eq
    obtain ⟨member, inMembers, rfl⟩ := List.mem_map.mp mem
    exact (List.nodup_cons.mp nodup).1
      (List.mem_map.mpr ⟨member, inMembers, d_named.trans same.symm⟩)
  have covers : ∀ name function, moduleFunctions members name = some function →
      CountedSignature.functions signatures name = some function := by
    intro name function lookup
    obtain ⟨d, mem, rfl⟩ := moduleFunctions_mapped lookup
    obtain ⟨signature, signature_eq, -, -, functions_eq⟩ := named d mem
    unfold CountedSignature.functions
    rw [signature_eq]
    exact congrArg some (Option.some.inj (functions_eq.symm.trans lookup))
  have calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures
      (module.coveredCall callProfile (members.map Input.declaration) callee costs) :=
    BodyModule.coveredCallsChecked covers covered.declaration_eq
    (fun name signature some_eq => (onlyMembers name signature some_eq).2)
  have claim := input.coveredCasesModuleRefines inline (covered.cons input.declaration fresh)
    (by rw [List.map_cons, List.map_map]; exact nodup) callee baseContext_eq
    (by rw [declaration_eq]; exact List.mem_cons_self ..) calls
    (by rw [declaration_eq]; exact checked)
    (by rw [declaration_eq]; exact notExtern input (List.mem_cons_self ..))
    (by rw [declaration_eq]; exact distinct input (List.mem_cons_self ..))
  rw [declaration_eq, function_eq] at claim
  exact claim

end Closing.Input

end CertiLean.EndToEnd
