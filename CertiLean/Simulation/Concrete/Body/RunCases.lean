/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Cases
public import CertiLean.Simulation.Concrete.Body.RunValidate
public import CertiLean.Simulation.Concrete.Heap.Run.ObjTag

import all Lean.Compiler.LCNF.Basic

/-!
# The check of a run body that begins with object `cases`

* `BodyProfile.checkObjectCases … witness code`: a tree of object `cases` on locals of object
  type, whose alternatives emit no join points, with leaves that pass `BodyProfile.checkRun` on
  the same locals at the same headroom. Linear in the nodes of the body.
* `BodyProfile.checkRunCases`: `checkObjectCases` or `checkRun`.
* `BodyProfile.checkRunCases_sound`: a body that passes `checkRunCases` is `RunCasesReady`
  (`Heap/Run/ObjTag.lean`) at the fact `ConstructorsTagged` (`Body/Covered/Cases.lean`), under which
  every local holds a constructor value: each `cases` of the tree is `RunCasesReady.objectCases`,
  and each leaf is `RunCasesReady.run` by `BodyProfile.checkRun_sound`.

Every program, callee, witness, headroom and owned and borrowed locals.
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

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives}

mutual

/-- `profile.checkObjectCases release decHeader callee statics onces runCalls strict
finalHeadroom headroom owned borrowed witness code`: `code` is a `cases` on a local of object type
whose alternatives pass `checkObjectCasesArms` against the arms of the witness `.cases arms`. -/
def BodyProfile.checkObjectCases
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (callee : GeneratedCallee program runtime) (statics : List (Name × Clight.Ident))
    (onces : List (OnceTarget program))
    (runCalls : List (RunCallTarget program runtime projectionIds primitives))
    (strict : Bool) (finalHeadroom headroom : Nat) (owned borrowed : List FVarId) :
    BodyWitness → Code .impure → Bool
  | .cases arms, .cases (.mk _ _ discriminant alternatives) =>
      (match callee.directContext.localType discriminant with
        | some type => Direct.isObjectType type
        | none => false) &&
        BodyProfile.checkObjectCasesArms profile release decHeader callee statics onces runCalls
          strict finalHeadroom headroom owned borrowed arms alternatives.toList
  | _, _ => false
  termination_by structural witness => witness

/-- `profile.checkObjectCasesArms … arms alternatives`: one witness of `arms` for each
alternative of `alternatives`, in order; each alternative emits no join points and passes
`checkObjectCases` or `checkRun` on the same locals. -/
def BodyProfile.checkObjectCasesArms
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (callee : GeneratedCallee program runtime) (statics : List (Name × Clight.Ident))
    (onces : List (OnceTarget program))
    (runCalls : List (RunCallTarget program runtime projectionIds primitives))
    (strict : Bool) (finalHeadroom headroom : Nat) (owned borrowed : List FVarId) :
    List BodyWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      (match Direct.emitJoinPoints callee.directContext alternative.getCode with
        | .ok [] => true
        | _ => false) &&
        (BodyProfile.checkObjectCases profile release decHeader callee statics onces runCalls
            strict finalHeadroom headroom owned borrowed arm alternative.getCode ||
          profile.checkRun release decHeader callee statics onces runCalls strict finalHeadroom
            arm headroom owned borrowed alternative.getCode) &&
        BodyProfile.checkObjectCasesArms profile release decHeader callee statics onces runCalls
          strict finalHeadroom headroom owned borrowed arms alternatives
  | _, _ => false
  termination_by structural arms => arms

end

/-- `profile.checkRunCases … witness code`: `code` passes `checkObjectCases` or `checkRun`. -/
def BodyProfile.checkRunCases
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (decHeader :
      Option
        (PLift
          (Nonempty
            (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
              runtimeHeader))))
    (callee : GeneratedCallee program runtime) (statics : List (Name × Clight.Ident))
    (onces : List (OnceTarget program))
    (runCalls : List (RunCallTarget program runtime projectionIds primitives))
    (strict : Bool) (finalHeadroom headroom : Nat) (owned borrowed : List FVarId)
    (witness : BodyWitness) (code : Code .impure) : Bool :=
  profile.checkObjectCases release decHeader callee statics onces runCalls strict finalHeadroom
      headroom owned borrowed witness code ||
    profile.checkRun release decHeader callee statics onces runCalls strict finalHeadroom witness
      headroom owned borrowed code

end

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
  {callee : GeneratedCallee program runtime} {finalHeadroom : Nat}
  {pointers : List (Name × Clight.Ident)}
  {onces : List (OnceTarget program)}
  {runCalls : List (RunCallTarget program runtime projectionIds primitives)} {strict : Bool}
  {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
  {release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader))}
  {decHeader :
    Option
      (PLift
        (Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader)))}
  {headroom : Nat} {owned borrowed : List FVarId}

mutual

/-- `BodyProfile.checkObjectCases` is sound: a body of `callee` whose returns have the
representation of its result type and that passes the check is `RunCasesReady` at the fact
`ConstructorsTagged`. -/
theorem BodyProfile.checkObjectCases_sound
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ∀ (witness : BodyWitness) (code : Code .impure),
      ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code →
      profile.checkObjectCases release decHeader callee pointers onces runCalls strict
          finalHeadroom headroom owned borrowed witness code = true →
      RunCasesReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
          headroom owned borrowed ConstructorsTagged code
  | .cases arms, code, returns, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyProfile.checkObjectCases, Bool.and_eq_true] at checked
          obtain ⟨objectCheck, armsChecked⟩ := checked
          split at objectCheck
          · rename_i type lookup
            cases returns with
            | cases alternativesReady =>
                have arms :=
                  BodyProfile.checkObjectCasesArms_sound baseContext_eq namesNodup arms
                    alternatives alternativesReady armsChecked
                exact .objectCases lookup objectCheck
                  (fun _ _ tagged read => tagged.locals read) (fun alternative member =>
                    (arms alternative member).1) fun alternative member =>
                    (arms alternative member).2
          · cases objectCheck
      | _ => simp [BodyProfile.checkObjectCases] at checked
  | .hole, _, _, checked | .leaf, _, _, checked | .value _, _, _, checked
  | .setters _, _, _, checked | .call _ _, _, _, checked | .rc _, _, _, checked
  | .pap _, _, _, checked | .read _, _, _, checked | .once _ _, _, _, checked
  | .arrayCall _, _, _, checked | .rowCall _ _, _, _, checked | .isShared _, _, _, checked => by
      simp [BodyProfile.checkObjectCases] at checked
  termination_by structural witness => witness

/-- `BodyProfile.checkObjectCasesArms` is sound: each alternative emits no join points and is
`RunCasesReady` at the fact `ConstructorsTagged`. -/
theorem BodyProfile.checkObjectCasesArms_sound
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ∀ (arms : List BodyWitness) (alternatives : List (Alt .impure)),
      (∀ alternative ∈ alternatives,
        ReturnTypeReadiness.AltReady callee.directContext callee.declaration.type alternative) →
      profile.checkObjectCasesArms release decHeader callee pointers onces runCalls strict
          finalHeadroom headroom owned borrowed arms alternatives = true →
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [] ∧
          RunCasesReady certified program runtime projectionIds primitives callee.directContext
            callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
            headroom owned borrowed ConstructorsTagged alternative.getCode
  | [], [], _, _ => fun _ member => nomatch member
  | [], _ :: _, _, checked => by simp [BodyProfile.checkObjectCasesArms] at checked
  | _ :: _, [], _, checked => by simp [BodyProfile.checkObjectCasesArms] at checked
  | arm :: arms, first :: alternatives, returns, checked => by
      simp only [BodyProfile.checkObjectCasesArms, Bool.and_eq_true, Bool.or_eq_true] at checked
      obtain ⟨⟨joinPoints, armChecked⟩, restChecked⟩ := checked
      intro alternative member
      rcases List.mem_cons.mp member with same | member
      · subst same
        have codeReady :
            ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type
              alternative.getCode := by
          cases returns alternative List.mem_cons_self with
          | constructor hcode => exact hcode
          | default hcode => exact hcode
        refine ⟨?_, ?_⟩
        · split at joinPoints
          · assumption
          · cases joinPoints
        · rcases armChecked with objectChecked | runChecked
          · exact BodyProfile.checkObjectCases_sound baseContext_eq namesNodup arm
              alternative.getCode codeReady objectChecked
          · exact .run (BodyProfile.checkRun_sound baseContext_eq namesNodup arm headroom owned
              borrowed alternative.getCode codeReady runChecked)
      · exact BodyProfile.checkObjectCasesArms_sound baseContext_eq namesNodup arms alternatives
          (fun other member => returns other (List.mem_cons_of_mem _ member)) restChecked
          alternative member
  termination_by structural arms => arms

end

/-- **`BodyProfile.checkRunCases` is sound.** A body of `callee` whose returns have the
representation of its result type and that passes `checkRunCases` from `headroom` on the owned
locals `owned` and the borrowed ones `borrowed` is `RunCasesReady` on them to `finalHeadroom` at the
fact `ConstructorsTagged`: `checkObjectCases_sound`, or `RunCasesReady.run` of `checkRun_sound`. -/
theorem BodyProfile.checkRunCases_sound
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {witness : BodyWitness} {code : Code .impure}
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code)
    (checked :
      profile.checkRunCases release decHeader callee pointers onces runCalls strict finalHeadroom
        headroom owned borrowed witness code = true) :
    RunCasesReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
        headroom owned borrowed ConstructorsTagged code := by
  simp only [BodyProfile.checkRunCases, Bool.or_eq_true] at checked
  rcases checked with objectChecked | runChecked
  · exact BodyProfile.checkObjectCases_sound baseContext_eq namesNodup witness code returns
      objectChecked
  · exact .run (BodyProfile.checkRun_sound baseContext_eq namesNodup witness headroom owned
      borrowed code returns runChecked)

/--
**A generated function whose body passes `checkRunCases` on its parameters has the counted call
(compiler IR → C refinement).** When the body of `callee` passes `BodyProfile.checkRunCases` at the run call
targets `runCalls` with no statics and no once cells, all its parameters owned and no borrowed
local, at a runtime with the object-tag layer `layer`, the parameters have distinct names and no
identifier of a definition of the program is a local of the function (`globalsAbsent`), every run
from `CountedArgumentsReady` arguments whose entry state is `ConstructorsTagged` (`tagged`) is a
`CountedClightCallReturn`: `CountedClightCallReturnAt.of_countedReturnRecursive` with
`RunCasesReady.countedReturnRecursiveWith` of `checkRunCases_sound`, where no local of the function
shadows `lean_obj_tag` (`objectTagLocalAbsent`). This holds for every body the check accepts.
-/
theorem BodyProfile.checkRunCases_countedClightCallReturn
    (layer : ObjectTagLayer program runtime)
    {witness : BodyWitness}
    (checked :
      profile.checkRunCases release decHeader callee [] [] runCalls strict finalHeadroom headroom
        (callee.declaration.params.toList.map Param.fvarId) [] witness callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (globals : globalsAbsent program callee.lowered.function = true)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (entry : CertiLean.Runtime.CountedArgumentsReady arguments state)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (tagged : ConstructorsTagged entryState)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [directContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have ready :=
    BodyProfile.checkRunCases_sound (certified := certified) baseContext_eq
      (by rw [checkedProgramInput]; exact certified.definitionNamesNodup) callee.returnTypesReady
      checked
  intro reserved allocation memory argumentValues relation counts valid related casted
  exact
    CountedClightCallReturnAt.of_countedReturnRecursive (premise := fun _ _ _ => True) callee
      (fun _ _ _ _ _ allocated _ _ =>
        ready.countedReturnRecursiveWith (staticValue := fun _ => .tagged 0) checkedProgramInput
          directTarget callee.functionNames
          (Simulation.programNatLiteralTargetCompatibilityAtDeclaration certified
            directContext_eq rfl)
          (StaticValues.placed_nil _ _ _ _ _) (fun _ member => nomatch member)
          (fun _ member => nomatch member) (fun _ member => nomatch member)
          (fun _ member => nomatch member) (fun _ member => nomatch member)
          (fun _ member => nomatch member) (globalsAbsent_sound globals) layer
          (callee.functionNames.objectTagLocalAbsent allocated
            (GeneratedMain.InlineHeaderClight.objectTagIdentifiers layer.ids) layer.identifier))
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      ⟨⟨CertiLean.Runtime.OwnedPersistentReady.of_bindParams nodup bound
          (entry.of_heap_eq (state' := Source.Model.enter state) rfl rfl),
        fun _ member => by simp at member⟩, tagged⟩
      execution reserved allocation memory argumentValues relation counts valid trivial related
      casted

/--
`TaggedArgumentsCountedRefines program runtime projectionIds primitives function declaration code
headroom finalHeadroom`: the call of `function` refines `code` from `headroom` to `finalHeadroom`
(`CountedClightCallReturn`) on every run of `code` from arguments of the parameter types of
`declaration` that are `ArgumentsReady` on the caller state, from a caller state whose entry frame
is `ConstructorsTagged` and in which every argument is a constructor value
(`ObjectTagDiscriminant`).
-/
def TaggedArgumentsCountedRefines (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (headroom finalHeadroom : Nat) : Prop :=
  ∀ (arguments : List CertiLean.Runtime.Value) (state entryState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) (bodyState : CertiLean.Runtime.State),
    CertiLean.Runtime.ArgumentsReady arguments state →
    ConstructorsTagged (Source.Model.enter state) →
    (∀ argument ∈ arguments, ObjectTagDiscriminant (Source.Model.enter state) argument) →
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
        (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState code
        (.returned result bodyState) →
    CountedClightCallReturn program runtime projectionIds function
      (GeneratedValueType · declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result

/--
**A generated function whose body passes `checkRunCases` on its parameters refines it from tagged
`ArgumentsReady` arguments (compiler IR → C refinement).** Under the premises of
`BodyProfile.checkRunCases_countedClightCallReturn`, the function has
`TaggedArgumentsCountedRefines` from `headroom` to `finalHeadroom`: `ArgumentsReady` arguments are
`CountedArgumentsReady` (`ArgumentsReady.counted`), and binding constructor values in a
`ConstructorsTagged` frame gives a `ConstructorsTagged` entry state
(`ConstructorsTagged.bindParams`). This holds for every body the check accepts.
-/
theorem BodyProfile.checkRunCases_taggedArgumentsCountedRefines
    (layer : ObjectTagLayer program runtime)
    {witness : BodyWitness}
    (checked :
      profile.checkRunCases release decHeader callee [] [] runCalls strict finalHeadroom headroom
        (callee.declaration.params.toList.map Param.fvarId) [] witness callee.code = true)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (globals : globalsAbsent program callee.lowered.function = true) :
    TaggedArgumentsCountedRefines program runtime projectionIds primitives callee.lowered.function
      callee.declaration callee.code headroom finalHeadroom :=
  fun _ _ _ _ _ entry tagged argumentsTagged typed bound execution =>
    BodyProfile.checkRunCases_countedClightCallReturn layer checked checkedProgramInput
      baseContext_eq nodup globals entry.counted typed bound
      (ConstructorsTagged.bindParams bound argumentsTagged tagged) execution

end CertiLean.CompCert.V318.Concrete.Runtime
