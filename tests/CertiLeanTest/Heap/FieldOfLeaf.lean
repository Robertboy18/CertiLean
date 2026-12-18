/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CoveredLeafCheck
import CertiLeanTest.Heap.FieldOfCovered
import CertiLean.Tactic.Axioms

/-!
# A projection `let` in a body with big-number leaves: `EndToEnd.FieldOf` at `field`

The body of `field` (`Heap/FieldOfCovered.lean`), `let fst.2 := oproj[0] p.1; let _x.3 := unbox
fst.2; return _x.3`, as a `CoveredLeafReady` body whose first node is the constructor
`CoveredLeafReady.projection` and whose rest is a covered run (`CoveredLeafReady.covered`), at no
owned parameter, for every runtime, caller frame, room, list of declarations, function map and
further entry premise `extra`. The premises of the constructor hold at the recorded module: the
emitted program and its composites (`emittedProgram`, `checked_composites`), the emitted function
names of the generated function of `field` (`GeneratedCallee.functionNames`) and the Nat literal
target compatibility of its context (`programNatLiteralTargetCompatibilityAtDeclaration`).
`field_checkedLeafReady`: the same body passes `checkLeafBodyAt true` with one `let` in front, so
it is `CoveredLeafReady` by `checkLeafBodyAt_sound`, whose premise `projectionFacts` holds at the
recorded module, at the runtime with the reference-count rules and every base whose extension has
the constructor and scalar-store rules. This is one example; the constructor, the check and their
soundness (`CoveredLeafReady.leafRecursiveWith`, `CoveredLeafReady.returnsAt`,
`checkLeafBodyAt_sound`) hold for every program.
-/

namespace CertiLeanTest.Heap.FieldOfLeaf

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.FieldOf
open CertiLeanTest.Heap.FieldOf
open CertiLeanTest.Heap.FieldOfCovered

/-- The body of `field` is `CoveredLeafReady` at no owned parameter, for every runtime, caller
frame, room, list of declarations `P`, function map and premise `extra`: the projection of the
borrowed `p.1` is `CoveredLeafReady.projection`, and the `UInt32` unbox and the return of `_x.3`
are a covered run. -/
theorem field_coveredLeafReady (runtime : Concrete.Runtime.Interface)
    (frame : List CertiLean.Runtime.Value) (headroom : Nat) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    CoveredLeafReady programCertificate checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee runtime).directContext (fieldCallee runtime).declaration.type
      (fieldCallee runtime).lowered.function (coveredSignatures runtime) frame headroom P
      functions extra (headroom + 0) [] (fieldCallee runtime).code :=
  .projection rfl emittedProgram checked_composites (fieldCallee runtime).functionNames
    (programNatLiteralTargetCompatibilityAtDeclaration programCertificate rfl rfl) rfl rfl
    (fun _ member => nomatch member)
    (.covered
      (.unbox rfl emittedProgram prims_withPartialApply_boxingRefinement rfl rfl
        (fun _ member => nomatch member)
        (scalarLocal_sound (show scalarLocal fieldContext unboxLet.fvarId = true by kernel_rfl))
        (.return (uniqFVarId 3)
          (fieldCallee runtime).returnTypesReady.letDecl_next.letDecl_next.returned
          (Nat.le_refl _) (List.Mem.head _))))

/-- The body of `field` passes `checkLeafBodyAt true` at no owned local with one `let` in front
(evaluated by the kernel), so it is `CoveredLeafReady` from every final headroom to itself, for
every base runtime whose extension has the constructor and scalar-store rules, caller frame, list
of declarations `P`, function map and premise `extra`: `checkLeafBodyAt_sound` at the extern check
that accepts nothing, the covered check of `checkCoveredBody_sound` at the inline header, and the
projection facts of the recorded module. -/
theorem field_checkedLeafReady (base : Concrete.Runtime.Interface)
    (constructorLayer :
      ConstructorRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (setterLayer : ScalarSetRuntimeLayer.Includes (RefCountRuntimeLayer.extend base) checked)
    (frame : List CertiLean.Runtime.Value) (finalHeadroom : Nat) (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    CoveredLeafReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection basePrimitives
      (fieldCallee (RefCountRuntimeLayer.extend base)).directContext
      (fieldCallee (RefCountRuntimeLayer.extend base)).declaration.type
      (fieldCallee (RefCountRuntimeLayer.extend base)).lowered.function
      (coveredSignatures (RefCountRuntimeLayer.extend base)) frame finalHeadroom P functions extra
      finalHeadroom [] (fieldCallee (RefCountRuntimeLayer.extend base)).code := by
  obtain ⟨decrementHeader⟩ := CertiLean.EndToEnd.inlineDecrementHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  obtain ⟨incrementHeader⟩ := CertiLean.EndToEnd.inlineOwnershipHeader
    CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq
  exact checkLeafBodyAt_sound (budget := 0) LeafExternsChecked.none
    (fun ready accepted =>
      checkCoveredBody_sound (budget := 0) (RefCountRuntimeLayer.includes_extend base)
        ⟨fun step => step, fun step => step⟩ incrementHeader decrementHeader
        ⟨rfl, emittedProgram, checked_composites,
          ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩,
          CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.boxCertificate_of_build _ _ _
            CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
        ⟨⟨_, rfl⟩, fun _ _ _ _ evaluation => evaluation,
          CertiLean.EmitC.GeneratedMain.InlineRuntimeHeaderClight.literalCertificate_of_build
            _ _ _ CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩
        ⟨constructorLayer, inlineObjectSetHeader, setterLayer,
          ⟨ScalarSetters.ofInlineBuild
            CertiLean.EndToEnd.Config.lp64InlineClosureFacts.header_eq⟩,
          rfl⟩
        CoveredCallsChecked.none finalHeadroom ready accepted)
    (Nat.zero_le _)
    (fun _ => ⟨rfl, emittedProgram, checked_composites,
      ⟨(fieldCallee (RefCountRuntimeLayer.extend base)).functionNames⟩,
      programNatLiteralTargetCompatibilityAtDeclaration programCertificate rfl rfl⟩)
    (fieldCallee (RefCountRuntimeLayer.extend base)).returnTypesReady
    (show checkLeafBodyAt true fieldContext (fun _ _ => none) (fun _ _ => none) 3 0 1 [] fieldCode
      = true by kernel_rfl)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms field_coveredLeafReady field_checkedLeafReady

end CertiLeanTest.Heap.FieldOfLeaf
