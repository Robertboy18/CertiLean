/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.RunCases

import all Lean.Compiler.LCNF.Basic

/-!
# Object `cases` trees on one local, at any fact that tags it

`BodyProfile.checkRunCases_sound` (`Body/RunCases.lean`) gives `RunCasesReady` at the fact
`ConstructorsTagged`, under which every local holds a constructor value. A body that begins with
a call and then does object `cases` on the call result needs the same at a weaker fact: only the
result is known to hold a constructor value.

* `BodyWitness.objectCasesAt discriminant witness code`: every object `cases` of the tree that
  `BodyProfile.checkObjectCases` checks against `witness` is on the local `discriminant`.
* `BodyProfile.checkObjectCases_soundAt`, `BodyProfile.checkRunCases_soundAt`: a body that passes
  `checkObjectCases` (or `checkRunCases`) and whose tree is on `discriminant` is `RunCasesReady` at
  every fact `extra` in whose states `discriminant` holds a constructor value
  (`ObjectTagDiscriminant`).

Every program, callee, witness, headroom, owned and borrowed locals, local and fact.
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

mutual

/-- `witness.objectCasesAt discriminant code`: every `cases` that `witness` takes as a `cases`
node of `code`, down the arms, is on `discriminant`. Other nodes pass. -/
def BodyWitness.objectCasesAt (discriminant : FVarId) : BodyWitness → Code .impure → Bool
  | .cases arms, .cases (.mk _ _ scrutinee alternatives) =>
      scrutinee == discriminant &&
        BodyWitness.objectCasesArmsAt discriminant arms alternatives.toList
  | _, _ => true
  termination_by structural witness => witness

/-- `objectCasesArmsAt discriminant arms alternatives`: `objectCasesAt` for each arm and its
alternative, in order. -/
def BodyWitness.objectCasesArmsAt (discriminant : FVarId) :
    List BodyWitness → List (Alt .impure) → Bool
  | arm :: arms, alternative :: alternatives =>
      BodyWitness.objectCasesAt discriminant arm alternative.getCode &&
        BodyWitness.objectCasesArmsAt discriminant arms alternatives
  | _, _ => true
  termination_by structural arms => arms

end

section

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
  {extra : CertiLean.Runtime.State → Prop} {discriminant : FVarId}

mutual

/-- `BodyProfile.checkObjectCases` is sound at a fact that tags one local: a body of `callee`
whose returns have the representation of its result type, that passes the check, and whose tree
is on `discriminant`, is `RunCasesReady` at every fact `extra` in whose states `discriminant`
holds a constructor value. -/
theorem BodyProfile.checkObjectCases_soundAt
    (tagged :
      ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
        extra sourceState → sourceState.read discriminant = some value →
          ObjectTagDiscriminant sourceState value)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ∀ (witness : BodyWitness) (code : Code .impure),
      ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code →
      profile.checkObjectCases release decHeader callee pointers onces runCalls strict
          finalHeadroom headroom owned borrowed witness code = true →
      witness.objectCasesAt discriminant code = true →
      RunCasesReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
          headroom owned borrowed extra code
  | .cases arms, code, returns, checked, onlyAt => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, scrutinee, ⟨alternatives⟩⟩
          simp only [BodyProfile.checkObjectCases, Bool.and_eq_true] at checked
          simp only [BodyWitness.objectCasesAt, Bool.and_eq_true, beq_iff_eq] at onlyAt
          obtain ⟨objectCheck, armsChecked⟩ := checked
          obtain ⟨same, armsAt⟩ := onlyAt
          split at objectCheck
          · rename_i type lookup
            cases returns with
            | cases alternativesReady =>
                have arms :=
                  BodyProfile.checkObjectCasesArms_soundAt tagged baseContext_eq namesNodup arms
                    alternatives alternativesReady armsChecked armsAt
                exact .objectCases lookup objectCheck
                  (fun sourceState value holds read => tagged sourceState value holds (same ▸ read))
                  (fun alternative member =>
                    (arms alternative member).1) fun alternative member =>
                    (arms alternative member).2
          · cases objectCheck
      | _ => simp [BodyProfile.checkObjectCases] at checked
  | .hole, _, _, checked, _ | .leaf, _, _, checked, _ | .value _, _, _, checked, _
  | .setters _, _, _, checked, _ | .call _ _, _, _, checked, _ | .rc _, _, _, checked, _
  | .pap _, _, _, checked, _ | .read _, _, _, checked, _ | .once _ _, _, _, checked, _
  | .arrayCall _, _, _, checked, _ | .rowCall _ _, _, _, checked, _
  | .isShared _, _, _, checked, _ | .objectSet _, _, _, checked, _
  | .setTag _, _, _, checked, _ => by
      simp [BodyProfile.checkObjectCases] at checked
  termination_by structural witness => witness

/-- `BodyProfile.checkObjectCasesArms` is sound at a fact that tags one local: each alternative
emits no join points and is `RunCasesReady` at `extra`. -/
theorem BodyProfile.checkObjectCasesArms_soundAt
    (tagged :
      ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
        extra sourceState → sourceState.read discriminant = some value →
          ObjectTagDiscriminant sourceState value)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    ∀ (arms : List BodyWitness) (alternatives : List (Alt .impure)),
      (∀ alternative ∈ alternatives,
        ReturnTypeReadiness.AltReady callee.directContext callee.declaration.type alternative) →
      profile.checkObjectCasesArms release decHeader callee pointers onces runCalls strict
          finalHeadroom headroom owned borrowed arms alternatives = true →
      BodyWitness.objectCasesArmsAt discriminant arms alternatives = true →
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [] ∧
          RunCasesReady certified program runtime projectionIds primitives callee.directContext
            callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
            headroom owned borrowed extra alternative.getCode
  | [], [], _, _, _ => fun _ member => nomatch member
  | [], _ :: _, _, checked, _ => by simp [BodyProfile.checkObjectCasesArms] at checked
  | _ :: _, [], _, checked, _ => by simp [BodyProfile.checkObjectCasesArms] at checked
  | arm :: arms, first :: alternatives, returns, checked, onlyAt => by
      simp only [BodyProfile.checkObjectCasesArms, Bool.and_eq_true, Bool.or_eq_true] at checked
      simp only [BodyWitness.objectCasesArmsAt, Bool.and_eq_true] at onlyAt
      obtain ⟨⟨joinPoints, armChecked⟩, restChecked⟩ := checked
      obtain ⟨armAt, restAt⟩ := onlyAt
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
          · exact BodyProfile.checkObjectCases_soundAt tagged baseContext_eq namesNodup arm
              alternative.getCode codeReady objectChecked armAt
          · exact .run (BodyProfile.checkRun_sound baseContext_eq namesNodup arm headroom owned
              borrowed alternative.getCode codeReady runChecked)
      · exact BodyProfile.checkObjectCasesArms_soundAt tagged baseContext_eq namesNodup arms
          alternatives (fun other member => returns other (List.mem_cons_of_mem _ member))
          restChecked restAt alternative member
  termination_by structural arms => arms

end

/-- **`BodyProfile.checkRunCases` is sound at a fact that tags one local.** A body of `callee`
whose returns have the representation of its result type, that passes `checkRunCases` from
`headroom` on the owned locals `owned` and the borrowed ones `borrowed`, and whose tree of object
`cases` is on `discriminant`, is `RunCasesReady` on them to `finalHeadroom` at every fact `extra`
in whose states `discriminant` holds a constructor value: `checkObjectCases_soundAt`, or
`RunCasesReady.run` of `checkRun_sound`. -/
theorem BodyProfile.checkRunCases_soundAt
    (tagged :
      ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
        extra sourceState → sourceState.read discriminant = some value →
          ObjectTagDiscriminant sourceState value)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {witness : BodyWitness} {code : Code .impure}
    (returns : ReturnTypeReadiness.CodeReady callee.directContext callee.declaration.type code)
    (checked :
      profile.checkRunCases release decHeader callee pointers onces runCalls strict finalHeadroom
        headroom owned borrowed witness code = true)
    (onlyAt : witness.objectCasesAt discriminant code = true) :
    RunCasesReady certified program runtime projectionIds primitives callee.directContext
      callee.declaration.type finalHeadroom pointers (onces.map OnceTarget.runEntry) strict
        headroom owned borrowed extra code := by
  simp only [BodyProfile.checkRunCases, Bool.or_eq_true] at checked
  rcases checked with objectChecked | runChecked
  · exact BodyProfile.checkObjectCases_soundAt tagged baseContext_eq namesNodup witness code
      returns objectChecked onlyAt
  · exact .run (BodyProfile.checkRun_sound baseContext_eq namesNodup witness headroom owned
      borrowed code returns runChecked)

end

end CertiLean.CompCert.V318.Concrete.Runtime
