/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.ScalarJoinsCheck

import all Lean.Compiler.LCNF.Basic

/-!
# The check of a covered body with scalar field reads in the arms of a byte `cases`

Lean 4.37 compiles a structure update whose new field value tests a `Bool` field, as
`{ m with keepAlive := m.keepAlive && should }`, to a read of the byte, a `cases` on it, and in an
arm the reads of the other fields, scalar ones among them, before a reset block:
`let k := sproj[n, 0] m; cases k | false => return m | true => (let r := oproj[0] m;
let f := sproj[n, 1] m; jp resetjp _x isShared := ...; ...)`. `checkScalarJoinsWith` takes the
byte read and then runs `checkCoveredJoinsWith` on the `cases`, whose arms take no scalar field
read.

* `checkScalarCasesOn context call resetCalls budget shaped layoutsOf fieldLayoutsOf owned selected
  fuel code`: `code` passes `checkScalarJoinsOn` at the field layouts `fieldLayoutsOf`, or, within
  `fuel` nested nodes, it is a scalar field read under the conditions of `checkScalarJoinsOn`
  before a body that passes the check, or, when `resetCalls = true`, a `cases` emitted as an `if`
  (`caseAlternativesUseSwitch`) on a local of type `UInt8` whose arms pass the check. Each node
  tries `checkScalarJoinsOn` first. `checkScalarCasesWith` is the check with no field layouts.
* `checkScalarCasesWith_of_scalarJoins`: every body that passes `checkScalarJoinsOn` passes
  `checkScalarCasesOn` at the same arguments.
* `checkScalarCasesOn_sound`: at the premises of `checkCoveredBody_sound`, a body that passes
  `checkScalarCasesOn … resetCalls … fieldLayoutsOf` from every state of a fact that gives
  `ScalarJoinsFact` and `FieldShapes fieldLayoutsOf` is `CoveredScalarJoinsReadyWith … resetCalls`
  from `finalHeadroom + budget` to `finalHeadroom` at that fact: a scalar field read is the
  constructor `scalarProjection`, a byte `cases` the constructor `scalarCases`, and the rest
  `checkScalarJoinsOn_sound`, at its premise `deleteHeader` (the runtime header declares
  `lean_del_object`, needed only at `arms = true`).

They hold for every program, context, frame, owned locals, layouts, selected arms, fact and body.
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
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- The check of a covered body after scalar field reads whose byte `cases` may hold scalar field
reads in their arms, with at most `fuel` nested nodes, at the field layouts `fieldLayoutsOf`: `code`
passes `checkScalarJoinsOnAt boxes` at `fuel` and `fieldLayoutsOf`; or it is a scalar field read
`let y := sproj[n, k] x` under the conditions of `checkScalarJoinsOn` (a result type with a scalar
field type `fieldType`, `k` a multiple of the width of `fieldType`, `8 * n + k < 2 ^ 32`, and a
local `y` of no object type that is not in `owned`, has no layouts and no field layouts and is no
discriminant of `selected`) before a body that passes the check; or, when `resetCalls = true`, a
`cases` emitted as an `if` on a local of type `UInt8` whose arms pass the check at the same `owned`
and `selected`. The locals are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`).
-/
def checkScalarCasesOnAt (boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) : Nat → Code .impure → (arms : Bool := false) → Bool
  | 0, code, arms =>
      checkScalarJoinsOnAt boxes context call resetCalls budget shaped layoutsOf fieldLayoutsOf
        owned selected 0 code arms
  | fuel + 1, code, arms =>
      checkScalarJoinsOnAt boxes context call resetCalls budget shaped layoutsOf fieldLayoutsOf
          owned selected (fuel + 1) code arms ||
        match code with
        | .let declaration next =>
            match declaration.value, scalarFieldTypeOf? declaration.type with
            | .sproj wordIndex offset _, some fieldType =>
                offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) == 0 &&
                  decide (8 * wordIndex + offset < UInt32.size) &&
                  scalarLocal context declaration.fvarId &&
                  owned.all (· != declaration.fvarId) &&
                  (layoutsOf declaration.fvarId).isNone &&
                  (fieldLayoutsOf declaration.fvarId).isNone &&
                  selected.all (·.1 != declaration.fvarId) &&
                  checkScalarCasesOnAt boxes context call resetCalls budget shaped layoutsOf
                    fieldLayoutsOf owned selected fuel next arms
            | _, _ => false
        | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
            resetCalls &&
              (match context.localType discriminant with
                | some type => isConstType ``UInt8 type
                | none => false) &&
              !caseAlternativesUseSwitch alternatives &&
              alternatives.all fun alternative =>
                checkScalarCasesOnAt boxes context call resetCalls budget shaped layoutsOf
                  fieldLayoutsOf owned selected fuel alternative.getCode arms
        | _ => false

/-- `checkScalarCasesOn`: `checkScalarCasesOnAt` with no tagged box step (`boxes = false`). -/
def checkScalarCasesOn (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) : Nat → Code .impure → (arms : Bool := false) → Bool :=
  fun fuel code arms =>
    checkScalarCasesOnAt false context call resetCalls budget shaped layoutsOf fieldLayoutsOf owned
      selected fuel code arms

/-- `checkScalarCasesWith context call resetCalls`: `checkScalarCasesOn` with no field layouts. -/
abbrev checkScalarCasesWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool) (budget : Nat) (shaped : List FVarId)
    (layoutsOf : FVarId → Option (List ConstructorLayout)) :
    List FVarId → List (FVarId × CtorInfo) → Nat → Code .impure → (arms : Bool := false) → Bool :=
  fun owned selected fuel code arms =>
    checkScalarCasesOn context call resetCalls budget shaped layoutsOf (fun _ => none) owned
      selected fuel code arms

/-- A body that passes `checkScalarJoinsOn` passes `checkScalarCasesOn` at the same arguments,
for every context, call check, budget, layouts, field layouts, owned locals, selected arms, fuel and
body; at no field layouts, a body that passes `checkScalarJoinsWith` passes
`checkScalarCasesWith`. -/
theorem checkScalarCasesWith_of_scalarJoins {context : Direct.Context}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    {resetCalls arms : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))} {owned : List FVarId}
    {selected : List (FVarId × CtorInfo)} {fuel : Nat} {code : Code .impure}
    (checked :
      checkScalarJoinsOn context call resetCalls budget shaped layoutsOf fieldLayoutsOf owned
        selected fuel code arms = true) :
    checkScalarCasesOn context call resetCalls budget shaped layoutsOf fieldLayoutsOf owned
      selected fuel code arms = true := by
  simp only [checkScalarJoinsOn] at checked
  cases fuel with
  | zero => simpa only [checkScalarCasesOn, checkScalarCasesOnAt] using checked
  | succ fuel => simp only [checkScalarCasesOn, checkScalarCasesOnAt, checked, Bool.true_or]

/-! The soundness theorem below takes the premises of `checkCoveredBody_sound`. -/

section Sound

variable
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (calls : CoveredCallsChecked directContext caller signatures call) (finalHeadroom : Nat)

include includes decrementRefinement incrementHeader decrementHeader lets literals constructors
    calls

/-- **Soundness of `checkScalarCasesOnAt`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes
`checkScalarCasesOnAt boxes … resetCalls … fieldLayoutsOf` is
`CoveredScalarJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at every
fact that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected` and
`FieldShapes fieldLayoutsOf`: a body that passes `checkScalarJoinsOnAt boxes` is
`checkScalarJoinsOnAt_sound`; a scalar field read is the constructor `scalarProjection`, whose
premise `factWrite` is `ScalarJoinsFact.write` at `ObjectsTagged.write_scalarLocal` and
`FieldShapes.write`; and a byte `cases` is the constructor `scalarCases`, whose arms are ready at
the same fact; for every final headroom, frame and fact. The premise `deleteHeader`, that the
runtime header declares `lean_del_object`, binds only at `arms = true`; the premise `boxFacts`, the
runtime facts of the tagged box step, only at `boxes = true`. -/
theorem checkScalarCasesOnAt_sound
    {boxes resetCalls arms : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {fuel : Nat} {code : Code .impure} {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarCasesOnAt boxes directContext call resetCalls budget shaped layoutsOf
        fieldLayoutsOf owned selected fuel code arms = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | 0, _, _, implies, ready, checked =>
      checkScalarJoinsOnAt_sound includes decrementRefinement incrementHeader decrementHeader lets
        literals constructors calls finalHeadroom deleteHeader boxFacts implies ready
        (by simpa only [checkScalarCasesOnAt] using checked)
  | fuel + 1, code, fact, implies, ready, checked => by
      simp only [checkScalarCasesOnAt, Bool.or_eq_true] at checked
      rcases checked with joinsChecked | checked
      · exact checkScalarJoinsOnAt_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom deleteHeader boxFacts
          implies ready joinsChecked
      split at checked
      · rename_i declaration next
        split at checked
        · rename_i wordIndex offset objectId fieldType valueShape found
          simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
          obtain ⟨aligned, fit, scalarChecked, freshChecked, unshapedChecked, unfieldedChecked,
            unselectedChecked, nextChecked⟩ := checked
          refine .scalarProjection valueShape (scalarFieldTypeOf?_sound found) aligned
            (of_decide_eq_true fit) (nextFact := fun state =>
              ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
                FieldShapes fieldLayoutsOf state) ?_
            (checkScalarCasesOnAt_sound deleteHeader boxFacts (fun _ held => held)
              ready.letDecl_next nextChecked)
          intro source value held _
          refine ⟨(implies source held).1.write (names_ne_of_all freshChecked) ?_ ?_
            ((implies source held).1.tagged.write_scalarLocal (scalarLocal_sound scalarChecked)),
            (implies source held).2.write (Option.isNone_iff_eq_none.mp unfieldedChecked)⟩
          · intro x _ known same
            have same : x = declaration.fvarId := congrArg FVarId.mk same
            rw [same, Option.isNone_iff_eq_none.mp unshapedChecked] at known
            cases known
          · exact fun pair member =>
              name_ne_of_bne (List.all_eq_true.mp unselectedChecked pair member)
        · cases checked
      · rename_i typeName resultType discriminant alternatives
        simp only [Bool.and_eq_true, List.all_eq_true] at checked
        obtain ⟨⟨⟨allowed, typeChecked⟩, route⟩, armsChecked⟩ := checked
        have discriminantType :
            directContext.localType discriminant = some ImpureType.uint8 := by
          split at typeChecked
          · rename_i type lookup
            rw [lookup, eq_of_isConstType typeChecked]
            rfl
          · cases typeChecked
        refine .scalarCases allowed discriminantType (by simpa using route)
          fun alternative member => ?_
        have codeReady :
            ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
          cases ready with
          | cases alternativesReady =>
            cases alternativesReady alternative member with
            | constructor hcode => exact hcode
            | default hcode => exact hcode
        exact checkScalarCasesOnAt_sound deleteHeader boxFacts implies codeReady
          (armsChecked alternative member)
      · cases checked

/-- **Soundness of `checkScalarCasesOn`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkScalarCasesOn … resetCalls … fieldLayoutsOf` is
`CoveredScalarJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at
every fact that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected` and
`FieldShapes fieldLayoutsOf`: `checkScalarCasesOnAt_sound` at `boxes = false`. The premise
`deleteHeader`, that the runtime header declares `lean_del_object`, binds only at `arms = true`. -/
theorem checkScalarCasesOn_sound
    {resetCalls arms : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)) :
    ∀ {fuel : Nat} {code : Code .impure} {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarCasesOn directContext call resetCalls budget shaped layoutsOf fieldLayoutsOf owned
        selected fuel code arms = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  checkScalarCasesOnAt_sound (boxes := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom deleteHeader nofun

end Sound

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
