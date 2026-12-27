/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Check
public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Simulation.Concrete.Heap.Covered.Read

/-!
# The check of a covered body after reads of the tables of its module

* `checkCoveredReads module callee call fuel budget owned code`: the check of a body of the
  generated callee `callee` that begins with reads of the tables of the call table `module`: each
  `let` that passes the ground read check (`BodyModule.checkGroundRead`) or the once read check of
  one of the once targets (`BodyModule.checkOnceRead`), whose local is not owned, is a read; the
  rest of the body passes `checkCoveredBody` in the direct context of the callee. Linear in the
  nodes of the body (each read costs the checks of the once targets).
* `checkCoveredReads_sound`: for every body that passes it and whose returns have the result
  representation, at the premises of `checkCoveredBody_sound`, the body is `CoveredReadReady` at
  the tables `module.statics` and `module.cells` on `owned` from `finalHeadroom + budget` to
  `finalHeadroom`. With `CoveredReadReady.countedReturnRecursive` this is the counted simulation
  of every such body of every program.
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
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    {returnType : Expr}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat}

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq

/-- `BodyModule.checkGroundRead` gives a ground read of `CoveredReadReady` at the table
`module.statics`, when the local of the `let` is not owned. -/
theorem BodyModule.checkGroundRead_covered {module : BodyModule program functions}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {headroom : Nat}
    {owned : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkGroundRead callee.toJoinedCallee declaration = true)
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (nextReady :
      CoveredReadReady certified program runtime projectionIds primitives callee.directContext
        returnType callee.lowered.function signatures frame finalHeadroom module.statics cells
        headroom owned next) :
    CoveredReadReady certified program runtime projectionIds primitives callee.directContext
      returnType callee.lowered.function signatures frame finalHeadroom module.statics cells
      headroom owned (.let declaration next) := by
  unfold BodyModule.checkGroundRead at checked
  split at checked
  · rename_i name arguments valueShape
    split at checked
    · rename_i info infoRequired
      split at checked
      · rename_i callMode
        split at checked
        · rename_i identifier identifierResolution
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
            Array.isEmpty_iff] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨empty, objectType⟩, notCurrent⟩, referenceMode⟩, parameters⟩,
            signatureObject⟩, notLocal⟩, member⟩ := checked
          subst empty
          rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
          exact .groundRead member valueShape objectType notCurrent infoRequired callMode
            referenceMode parameters signatureObject identifierResolution notLocal fresh nextReady
        · cases checked
      · cases checked
    · cases checked
  · cases checked

end ByteComparisons

section ByteComparisons

attribute [local instance high] EmitC.Utf8.Name.bytesBEq EmitC.Utf8.Name.bytesDecEq

/-- `BodyModule.checkOnceRead` gives a once read of `CoveredReadReady` at the table
`module.cells`, when the local of the `let` is not owned. -/
theorem BodyModule.checkOnceRead_covered {module : BodyModule program functions} {index : Nat}
    {pointers : List (Name × Clight.Ident)} {headroom : Nat}
    {owned : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkOnceRead callee.toJoinedCallee index declaration = true)
    (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
    (nextReady :
      CoveredReadReady certified program runtime projectionIds primitives callee.directContext
        returnType callee.lowered.function signatures frame finalHeadroom pointers module.cells
        headroom owned next) :
    CoveredReadReady certified program runtime projectionIds primitives callee.directContext
      returnType callee.lowered.function signatures frame finalHeadroom pointers module.cells
      headroom owned (.let declaration next) := by
  unfold BodyModule.checkOnceRead BodyModule.checkOnceReadAt at checked
  split at checked
  · rename_i target found
    split at checked
    · rename_i name arguments valueShape
      split at checked
      · rename_i info infoRequired
        split at checked
        · rename_i callMode
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
            Array.isEmpty_iff] at checked
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨same, empty⟩, typed⟩, notCurrent⟩, referenceMode⟩, parameters⟩,
            slotResolution⟩, cellResolution⟩, initResolution⟩, notLocal⟩ := checked
          subst same empty
          rw [EmitC.Utf8.Name.bytesBEq_eq] at notCurrent
          have type := eq_of_isConstType typed
          have member :
              (target.name, declaration.type, target.slot, target.cell) ∈ module.cells := by
            rw [type]
            exact List.mem_map_of_mem (f := OnceTarget.entry) (List.mem_of_getElem? found)
          exact .onceRead (ids := target.ids) member valueShape
            (by rw [type]; exact target.surfaceEmission) target.slotLowering
            (by rw [type]; exact target.readName) notCurrent infoRequired callMode referenceMode
            parameters target.onceResolution target.cellIdentifiers slotResolution cellResolution
            initResolution notLocal target.onceMember target.separated target.stateOffset
            target.initDefined fresh nextReady
        · cases checked
      · cases checked
    · cases checked
  · cases checked

end ByteComparisons

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- The read check of a `let` in a body of `callee`: a ground read of `module.statics`
(`BodyModule.checkGroundRead`) or a once read of one of the once targets of `module`
(`BodyModule.checkOnceRead`). -/
def BodyModule.checkCoveredRead (module : BodyModule program functions)
    (callee : GeneratedCallee program runtime) (declaration : LetDecl .impure) : Bool :=
  module.checkGroundRead callee.toJoinedCallee declaration ||
    (List.range module.onces.length).any fun index =>
      module.checkOnceRead callee.toJoinedCallee index declaration

/-- The check of a body of `callee` that begins with reads of the tables of `module`, with at most
`fuel` nested nodes, within the headroom `budget`: a `let` that passes `checkCoveredRead`, whose
local is not owned, is a read followed by a checked body; any other body passes `checkCoveredBody`
in the direct context of `callee` with the call check `call`. The locals are compared by the UTF-8
bytes of their names (`Utf8.FVarId.bytesBEq`). Linear in the nodes of the body. -/
def checkCoveredReads (module : BodyModule program functions)
    (callee : GeneratedCallee program runtime)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)) :
    Nat → Nat → List FVarId → Code .impure → Bool
  | fuel + 1, budget, owned, .let declaration next =>
      if module.checkCoveredRead callee declaration then
        !(owned.elem declaration.fvarId) && checkCoveredReads module callee call fuel budget owned next
      else checkCoveredBody callee.directContext call (fuel + 1) budget owned (.let declaration next)
  | fuel, budget, owned, code => checkCoveredBody callee.directContext call fuel budget owned code

/-- A body of `callee` that passes `checkCoveredReads` on `owned` within the headroom `budget`,
with a call check `call` that is `CoveredCallsChecked` at the function of `callee`, whose returns
have the result representation, is `CoveredReadReady` at the tables `module.statics` and
`module.cells` on `owned` from `finalHeadroom + budget` to `finalHeadroom`, for every final
headroom, at the premises of `checkCoveredBody_sound` (`includes`, `decrementRefinement`,
`incrementHeader`, `decrementHeader`, `lets`, `literals`, `constructors`). -/
theorem checkCoveredReads_sound (includes : RefCountRuntimeLayer.Includes runtime)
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
      (∃ functionDeclaration : Decl .impure, callee.directContext = {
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
    {module : BodyModule program functions}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (calls : CoveredCallsChecked callee.directContext callee.lowered.function signatures call) :
    ∀ {fuel budget : Nat} {owned : List FVarId} {code : Code .impure},
      ReturnTypeReadiness.CodeReady callee.directContext returnType code →
      checkCoveredReads module callee call fuel budget owned code = true →
      CoveredReadReady certified program runtime projectionIds primitives callee.directContext
        returnType callee.lowered.function signatures frame finalHeadroom module.statics
        module.cells (finalHeadroom + budget) owned code
  | fuel + 1, budget, owned, .let declaration next, ready, checked => by
      unfold checkCoveredReads at checked
      split at checked
      · rename_i read
        simp only [Bool.and_eq_true] at checked
        obtain ⟨notOwned, rest⟩ := checked
        have fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name := by
          intro other member same
          have same : other = declaration.fvarId := congrArg FVarId.mk same
          subst same
          simp at notOwned
          exact notOwned member
        have nextReady :=
          checkCoveredReads_sound includes decrementRefinement incrementHeader decrementHeader
            lets literals constructors calls ready.letDecl_next rest
        rcases Bool.or_eq_true_iff.mp read with ground | once
        · exact BodyModule.checkGroundRead_covered ground fresh nextReady
        · obtain ⟨index, _, once⟩ := List.any_eq_true.mp once
          exact BodyModule.checkOnceRead_covered once fresh nextReady
      · exact .covered
          (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader
            lets literals constructors calls finalHeadroom ready checked)
  | 0, _, _, _, ready, checked => .covered
      (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader lets
        literals constructors calls finalHeadroom ready checked)
  | _ + 1, _, _, .return _, ready, checked
  | _ + 1, _, _, .inc .., ready, checked
  | _ + 1, _, _, .dec .., ready, checked
  | _ + 1, _, _, .jp .., ready, checked
  | _ + 1, _, _, .jmp .., ready, checked
  | _ + 1, _, _, .cases _, ready, checked
  | _ + 1, _, _, .unreach _, ready, checked
  | _ + 1, _, _, .oset .., ready, checked
  | _ + 1, _, _, .uset .., ready, checked
  | _ + 1, _, _, .sset .., ready, checked
  | _ + 1, _, _, .setTag .., ready, checked
  | _ + 1, _, _, .del .., ready, checked => .covered
      (checkCoveredBody_sound includes decrementRefinement incrementHeader decrementHeader lets
        literals constructors calls finalHeadroom ready checked)

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
