/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Simulation.Concrete.SelfTail.BufferedLet

/-!
# The self tail calls under the holes of a body witness

The body validator (`BodyModule.checkAt`) leaves a `hole` node for a body certified by another
proof. A self tail call `let x := f args; return x` of the function being emitted is such a body:
its certificate `BodyReadyWith.selfTail` needs `tails = true` and the site of the call
(`SelfTailSite`), whose fields are decidable facts about the source code and the emitter's context.

* `selfTailCheck` decides them: `Direct.isTailCall` selects the block, and the arguments pass
  `selfTailArgumentsCheck` (no overwrite of a later parameter, the name and type conditions of the
  jump arguments, the erased argument at every `void` parameter); `SelfTailSite.ofCheck` builds the site from the check.
* `selfTailBufferedCheck` decides the fields of `SelfTailBufferedSite`, the self tail calls whose
  arguments the emitter saves in temporaries (`selfTailBufferedArgumentsCheck`: an overwrite of a
  later parameter, some changed parameter, no erased argument among the changed ones, the type
  condition of jump arguments, the erased argument at every `void` parameter); `SelfTailBufferedSite.ofCheck` builds the site from the check.
* `BodyProfile.checkSelfTails` checks that every body under a `hole` node of a witness passes
  `selfTailCheck` or `selfTailBufferedCheck`, with the header of `lean_box` in the profile.
* `BodyModule.checkAtWith_sound_selfTails`: a body that passes `BodyModule.checkAtWith` at any
  `drops` against a witness whose holes pass `BodyProfile.checkSelfTails` is certified at
  `tails = true` and that `drops`; `BodyModule.checkAt_sound_selfTails` is its case
  `drops = false` (`BodyModule.checkAt`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- Check each written C name against the argument reads that follow its write. -/
def OrderedReads.check (ctx : Direct.Context) :
    List (Param .impure) → List (Arg .impure) → Bool
  | p :: ps, _ :: args =>
    (NameReadiness.certifyJumpCNamesStable ctx [p] args).isSome && check ctx ps args
  | _, _ => true

/-- Each successful check protects all the remaining reads after that assignment. -/
theorem OrderedReads.of_check {ctx : Direct.Context} :
    ∀ {ps args}, check ctx ps args = true → OrderedReads ctx ps args
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, ok => by
    simp only [check, Bool.and_eq_true] at ok
    exact ⟨(Option.get _ ok.1).down, of_check ok.2⟩

/-- The emitter must choose the in-place branch. Check names only for
assignments actually made, retaining the type and erased-parameter checks. -/
def OrderedTail.check (ctx : Direct.Context) (d : LetDecl .impure) (k : Code .impure) : Bool :=
  Direct.isTailCall ctx (.let d k) &&
    match d.value with
    | .fap _ args =>
      let ps := selfTailNonvoidPairs ctx args
      let writes := selfTailAssignedPairs ctx args
      !Direct.overwritesLaterParameter (ps.map Prod.fst) (ps.map Prod.snd) &&
        OrderedReads.check ctx (writes.map Prod.fst) (writes.map Prod.snd) &&
        decide (Readiness.JumpArgumentTypesReady ctx (writes.map Prod.fst) (writes.map Prod.snd)) &&
        selfTailVoidErasedCheck ctx args
    | _ => false

/-- A checked site in the in-place branch of the tail-call emitter. -/
def OrderedTail.ofCheck {ctx : Direct.Context} {d : LetDecl .impure} {k : Code .impure}
    (ok : check ctx d k = true) : OrderedTail ctx d k := by
  unfold check at ok
  have ⟨selected, rest⟩ := Bool.and_eq_true_iff.mp ok
  let selection := isTailCall_decompose selected
  rw [selection.declarationValue] at rest
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at rest
  exact ⟨selection.argumentArray, selection.declarationValue, selected, rest.1.1.1,
    OrderedReads.of_check rest.1.1.2, rest.1.2, selfTailVoidErased_of_check rest.2⟩

/-- Whether the self tail call of the function of `directContext` with the arguments
`argumentArray` is lowered by the emitter's in-place branch: assigning the non-`void` parameters in
order overwrites no later parameter (`Direct.overwritesLaterParameter`), and the assigned
parameters and their arguments (`selfTailAssignedPairs`) meet the name condition
(`NameReadiness.certifyJumpCNamesStable`) and the type condition
(`Readiness.JumpArgumentTypesReady`) of jump arguments, and every `void` parameter takes the
erased argument (`selfTailVoidErasedCheck`). -/
def selfTailArgumentsCheck (directContext : Direct.Context)
    (argumentArray : Array (Arg .impure)) : Bool :=
  !Direct.overwritesLaterParameter
      ((selfTailNonvoidPairs directContext argumentArray).map Prod.fst)
      ((selfTailNonvoidPairs directContext argumentArray).map Prod.snd) &&
    (NameReadiness.certifyJumpCNamesStable directContext
      ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
      ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)).isSome &&
    decide
      (Readiness.JumpArgumentTypesReady directContext
        ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
        ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)) &&
    selfTailVoidErasedCheck directContext argumentArray

/-- Whether `let declaration; next` is a self tail call of the function of `directContext` that
the emitter lowers in place: `Direct.isTailCall` selects it and its arguments pass
`selfTailArgumentsCheck`. -/
def selfTailCheck (directContext : Direct.Context) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  Direct.isTailCall directContext (.let declaration next) &&
    match declaration.value with
    | .fap _ argumentArray => selfTailArgumentsCheck directContext argumentArray
    | _ => false

/-- The site of a self tail call that passes `selfTailCheck`: the arguments of the call that
`Direct.isTailCall` selects (`isTailCall_decompose`), and the conditions of
`selfTailArgumentsCheck` on them. -/
def SelfTailSite.ofCheck {directContext : Direct.Context} {declaration : LetDecl .impure}
    {next : Code .impure} (checked : selfTailCheck directContext declaration next = true) :
    SelfTailSite directContext declaration next :=
  have selected : Direct.isTailCall directContext (.let declaration next) = true :=
    (Bool.and_eq_true _ _ ▸ checked).1
  let selection := isTailCall_decompose selected
  have arguments : selfTailArgumentsCheck directContext selection.argumentArray = true := by
    have rest := (Bool.and_eq_true _ _ ▸ checked).2
    rw [selection.declarationValue] at rest
    exact rest
  have voidChecked := (Bool.and_eq_true _ _).mp arguments
  have conditions := (Bool.and_eq_true _ _).mp voidChecked.1
  have assigned := (Bool.and_eq_true _ _).mp conditions.1
  { argumentArray := selection.argumentArray
    value_eq := selection.declarationValue
    selected
    noOverwrite := by simpa using assigned.1
    stable := (Option.get _ assigned.2).down
    typesReady := of_decide_eq_true conditions.2
    voidErased := selfTailVoidErased_of_check voidChecked.2 }

/-- Whether the self tail call of the function of `directContext` with the arguments
`argumentArray` is lowered by the emitter's buffered branch: assigning the non-`void` parameters in
order overwrites a later parameter (`Direct.overwritesLaterParameter`), some parameter changes
(`selfTailAssignedPairs` is not empty), no changed parameter takes an erased argument, and the
changed parameters and their arguments meet the type condition of jump arguments
(`Readiness.JumpArgumentTypesReady`), and every `void` parameter takes the erased argument
(`selfTailVoidErasedCheck`). -/
def selfTailBufferedArgumentsCheck (directContext : Direct.Context)
    (argumentArray : Array (Arg .impure)) : Bool :=
  Direct.overwritesLaterParameter
      ((selfTailNonvoidPairs directContext argumentArray).map Prod.fst)
      ((selfTailNonvoidPairs directContext argumentArray).map Prod.snd) &&
    !(selfTailAssignedPairs directContext argumentArray).isEmpty &&
    (selfTailAssignedPairs directContext argumentArray).all
      (fun pair => !(pair.2 matches .erased)) &&
    decide
      (Readiness.JumpArgumentTypesReady directContext
        ((selfTailAssignedPairs directContext argumentArray).map Prod.fst)
        ((selfTailAssignedPairs directContext argumentArray).map Prod.snd)) &&
    selfTailVoidErasedCheck directContext argumentArray

/-- Whether `let declaration; next` is a self tail call of the function of `directContext` that
the emitter lowers through temporaries: `Direct.isTailCall` selects it and its arguments pass
`selfTailBufferedArgumentsCheck`. -/
def selfTailBufferedCheck (directContext : Direct.Context) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  Direct.isTailCall directContext (.let declaration next) &&
    match declaration.value with
    | .fap _ argumentArray => selfTailBufferedArgumentsCheck directContext argumentArray
    | _ => false

/-- The site of a buffered self tail call that passes `selfTailBufferedCheck`: the arguments of
the call that `Direct.isTailCall` selects (`isTailCall_decompose`), and the conditions of
`selfTailBufferedArgumentsCheck` on them. -/
def SelfTailBufferedSite.ofCheck {directContext : Direct.Context} {declaration : LetDecl .impure}
    {next : Code .impure} (checked : selfTailBufferedCheck directContext declaration next = true) :
    SelfTailBufferedSite directContext declaration next :=
  have selected : Direct.isTailCall directContext (.let declaration next) = true :=
    (Bool.and_eq_true _ _ ▸ checked).1
  let selection := isTailCall_decompose selected
  have arguments :
      selfTailBufferedArgumentsCheck directContext selection.argumentArray = true := by
    have rest := (Bool.and_eq_true _ _ ▸ checked).2
    rw [selection.declarationValue] at rest
    exact rest
  have voidChecked := (Bool.and_eq_true _ _).mp arguments
  have conditions := (Bool.and_eq_true _ _).mp voidChecked.1
  have first := (Bool.and_eq_true _ _).mp conditions.1
  have second := (Bool.and_eq_true _ _).mp first.1
  { argumentArray := selection.argumentArray
    value_eq := selection.declarationValue
    selected
    overwrite := second.1
    changed := by simpa using second.2
    notErased := fun pair member erased => by
      have kept := List.all_eq_true.mp first.2 pair member
      rw [erased] at kept
      exact absurd kept (by decide)
    typesReady := of_decide_eq_true conditions.2
    voidErased := selfTailVoidErased_of_check voidChecked.2 }

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime}

/-- `profile.checkSelfTails callee witness code`: every body under a `hole` node of `witness` in
`code` is a `let` that passes `selfTailCheck` or `selfTailBufferedCheck` in the emitter's
context of `callee`, and the
profile has the header certificate of `lean_box` (`boxHeader`). -/
def BodyProfile.checkSelfTails
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (callee : GeneratedCallee program runtime) (witness : BodyWitness) (code : Code .impure) :
    Bool :=
  (witness.holes code).all fun hole =>
    profile.boxHeader.isSome &&
      match hole with
      | .let declaration next =>
          selfTailCheck callee.directContext declaration next ||
            selfTailBufferedCheck callee.directContext declaration next
      | _ => false

/-- **The soundness of the body validator with self tail calls, at any `drops`.** For every
profile, call table, module `P`, generated callee `callee`, values of `counted` and `drops` and body
`code`, a witness that passes `BodyModule.checkAtWith` at `counted` and `drops` and whose bodies
under the `hole` nodes pass `BodyProfile.checkSelfTails` certifies `code` at `counted`, `drops`,
the tables `module.statics` and `module.cells`, and `tails = true`: each hole is certified by
`BodyReadyWith.selfTail` at the site `SelfTailSite.ofCheck` or by
`BodyReadyWith.selfTailBuffered` at the site `SelfTailBufferedSite.ofCheck`
(`BodyModule.checkAtWith_sound`). -/
theorem BodyModule.checkAtWith_sound_selfTails
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {counted drops : Bool} {witness : BodyWitness}
    {code : Code .impure}
    (checked : module.checkAtWith profile P callee counted drops witness code = true)
    (tailsChecked : profile.checkSelfTails callee witness code = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics module.cells true drops code := by
  refine BodyModule.checkAtWith_sound witness code (fun hole member => ?_) checked
  have holeChecked := List.all_eq_true.mp tailsChecked hole member
  rw [Bool.and_eq_true] at holeChecked
  obtain ⟨boxHeader, holeChecked⟩ := holeChecked
  obtain ⟨⟨⟨header⟩⟩, _⟩ := Option.isSome_iff_exists.mp boxHeader
  cases hole with
  | «let» declaration next =>
      by_cases inPlace : selfTailCheck callee.directContext declaration next = true
      · exact .selfTail rfl (SelfTailSite.ofCheck inPlace) header
      · have buffered : selfTailBufferedCheck callee.directContext declaration next = true := by
          simpa [inPlace] using holeChecked
        exact .selfTailBuffered rfl (SelfTailBufferedSite.ofCheck buffered)
  | _ => simp at holeChecked

/-- **The soundness of the body validator with self tail calls.** For every profile, call table,
module `P`, generated callee `callee`, value of `counted` and body `code`, a witness that passes
`BodyModule.checkAt` at `counted` and whose bodies under the `hole` nodes pass
`BodyProfile.checkSelfTails` certifies `code` at `counted`, the tables `module.statics` and
`module.cells`, and `tails = true` (`BodyModule.checkAtWith_sound_selfTails` at
`drops = false`). -/
theorem BodyModule.checkAt_sound_selfTails
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {counted : Bool} {witness : BodyWitness}
    {code : Code .impure}
    (checked : module.checkAt profile P callee counted witness code = true)
    (tailsChecked : profile.checkSelfTails callee witness code = true) :
    CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
      counted module.statics module.cells true false code :=
  BodyModule.checkAtWith_sound_selfTails (drops := false) checked tailsChecked

end

end CertiLean.CompCert.V318.Concrete.Runtime
