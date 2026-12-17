/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CountedShaped
import CertiLean.Simulation.Concrete.Body.ScalarShapedValidate

/-!
# Counted bodies with object `cases` and scalar field reads

A body often reads a scalar field of an object (`let y := sproj[n, k] x`) in an arm of an object
`cases` before a counted body, as `Lean.SourceInfo.getPos?` does with the `canonical` flag of a
synthetic position. The counted bodies with object `cases` (`CountedShapedReadyAt`) carry the
entry premise `CountsReady 0` only; a scalar read needs the scalar areas of the constructor
objects of the source heap related to the target memory (`ScalarHeapReady`).

* `CountedScalarShapedReadyAt … callee pointers cells claims shapes tails leaf code`: a body
  certified by `CountedShapedReadyAt` (`counted`), an object `cases` as in `CountedShapedReadyAt`
  whose arms are certified by `CountedScalarShapedReadyAt` (`objectTag`), or a
  `let y := sproj[n, k] x` or `let y := uproj[i] x` whose destination has no claim in `shapes`,
  before a certified body (`scalarProjection`, `usizeProjection`), or a `let y := x.i` (`oproj`)
  as in `CountedShapedReadyAt` before a certified body (`fieldProjection`), so that the reads may
  follow object projections, as in a body that rebuilds a structure with a scalar field.
* `CountedScalarShapedReadyAt.countedRecursive`: such a body has the framed simulation of
  `CountedShapedReadyAt.countedRecursive` under the entry premises `CountsReady 0` and
  `ScalarHeapReady`. A `counted` body drops `ScalarHeapReady`
  (`LocatedRecursiveWith.append_entryPremises`); the setup call of `lean_obj_tag` keeps both
  premises (`CountsReady.keepsPreserveTarget`, `ScalarHeapReady.keepsPreserveTarget`); a scalar
  read is `LocatedRecursiveWith.scalarProjectionLet` or `usizeProjectionLet`, whose getter call
  keeps both (`CountsReady.keepsLetAssign`, `ScalarHeapReady.keepsLetAssign`) and whose write of an
  unclaimed local keeps the heap-shape invariant (`heapInvariant_letPreserves_scalarProjection`,
  `heapInvariant_letPreserves_usizeProjection`).
* `BodyModule.validateCountedScalarShapedAtWith`: the validator of these bodies on a
  `ShapedWitness`: an `objectTag` node as in `BodyModule.validateCountedShapedAtWith` with arms
  under this validator, a `value` node at a `let` that passes `BodyProfile.checkFieldRead` before
  a body under this validator, a `value` node at an object projection that passes the checks of
  `BodyModule.validateCountedShapedAtWith` before a body under this validator, and a `body` node
  under `BodyModule.validateCountedShapedAtWith`;
  `BodyModule.validateCountedScalarShapedAtWith_sound` is its soundness at every object check that
  is sound for the claims.

It holds for every program, function, shape context and body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (HeapInvariant ShapeContext ObjectShape ShapeImplies altShapes fieldShape)

/--
`CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions callee
pointers cells claims shapes tails leaf code` certifies the body `code` of the generated function
`callee` of the module `P`:

* a body certified by `CountedShapedReadyAt` at the same tables, claims, shapes, `tails` and
  `leaf`;
* a `cases` on a local of object type, lowered to an `if` or a `switch` on `lean_obj_tag`, whose
  discriminant has in `shapes` a shape that implies a shape `claimed` of which `claims` holds, over
  the object-tag layer `layer` of `program` and `runtime`, with every arm certified at its witness
  `altShapes shapes discriminant alternative`;
* a `let y := sproj[n, k] x` at a scalar field type `fieldType` (`typed`) with `k` a multiple of
  the field's width (`aligned`) and `8 * n + k < 2 ^ 32` (`fit`), at little-endian primitives
  (`littleEndian`), the projection identifiers of the generated-main inline header, the
  generated-main definitions (`certificate`), the composite environment (`composites_eq`) and the
  scalar getters (`getters`) of `program`, whose destination has no claim in `shapes`
  (`unclaimed`), followed by a certified body;
* a `let y := uproj[i] x` at the type `usize` (`typed`) with `i < 2 ^ 31` (`bound`), under the
  same premises other than the byte order and the field layout, followed by a certified body;
* a `let y := x.i` (`oproj`) at an object type, as in `CountedShapedReadyAt`, followed by a
  certified body, so that a field read may follow an object projection.
-/
inductive CountedScalarShapedReadyAt
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident))
    (claims : ObjectShape → Prop) :
    ShapeContext → Bool → (Code .impure → Prop) → Code .impure → Prop where
  | counted
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {code : Code .impure}
      (ready :
        CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
          pointers cells claims shapes tails leaf code) :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf code
  | objectTag
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      {claimed : ObjectShape}
      (layer : ObjectTagLayer program runtime)
      (discriminantLookup :
        callee.directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (claim : claims claimed)
      (shape : ShapeImplies (shapes discriminant) (some claimed) = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CountedScalarShapedReadyAt certified program runtime projectionIds P primitives
            functions callee pointers cells claims (altShapes shapes discriminant alternative)
            tails leaf alternative.getCode) :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarProjection
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {wordIndex offset : Nat}
      {objectId : FVarId}
      {fieldType : ScalarFieldType}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
      (getters : GetterMembers program)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (unclaimed : shapes declaration.fvarId = none)
      (nextReady :
        CountedScalarShapedReadyAt certified program runtime projectionIds P primitives
          functions callee pointers cells claims shapes tails leaf next) :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf (.let declaration next)
  | usizeProjection
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
      (getters : GetterMembers program)
      (valueShape : declaration.value = .uproj index objectId)
      (typed : SupportedType.usize.expr = declaration.type)
      (bound : index < 2 ^ 31)
      (unclaimed : shapes declaration.fvarId = none)
      (nextReady :
        CountedScalarShapedReadyAt certified program runtime projectionIds P primitives
          functions callee pointers cells claims shapes tails leaf next) :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf (.let declaration next)
  | fieldProjection
      {shapes : ShapeContext}
      {tails : Bool}
      {leaf : Code .impure → Prop}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (shape : ShapeImplies (fieldShape (shapes objectId) index) (shapes declaration.fvarId) = true)
      (nextReady :
        CountedScalarShapedReadyAt certified program runtime projectionIds P primitives
          functions callee pointers cells claims shapes tails leaf next) :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf (.let declaration next)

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
  {shapes : ShapeContext}

namespace CountedScalarShapedReadyAt

/-- A certified body emits no join point outside the arms of its `cases`. -/
theorem emitJoinPoints_eq
    {callee : GeneratedCallee program runtime} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {tails : Bool} {leaf : Code .impure → Prop} {code : Code .impure}
    (ready :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] := by
  induction ready with
  | counted ready => exact ready.emitJoinPoints_eq
  | objectTag => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarProjection _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | usizeProjection _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | fieldProjection _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins

/-- The entry premises `CountsReady 0` and `ScalarHeapReady` survive the setup call of
`lean_obj_tag`. -/
theorem keepsPreserveTarget :
    ∀ premise ∈ [CountsReady 0, ScalarHeapReady], KeepsPreserveTarget premise := by
  intro premise member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact CountsReady.keepsPreserveTarget 0
  · exact ScalarHeapReady.keepsPreserveTarget

/-- The entry premises `CountsReady 0` and `ScalarHeapReady` survive a `let` run as a call and an
assignment into its destination local. -/
theorem keepsLetAssign :
    ∀ premise ∈ [CountsReady 0, ScalarHeapReady], KeepsLetAssign premise := by
  intro premise member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact CountsReady.keepsLetAssign 0
  · exact ScalarHeapReady.keepsLetAssign

/--
**The counted simulation of a certified body with object `cases` and scalar field reads, on the
states of the heap-shape invariant.** Under the premises of
`CountedShapedReadyAt.countedRecursive`, every body `code` certified by
`CountedScalarShapedReadyAt` at the ground statics `statics.pointers`, the once cells `cells`, the
constructor claims and the shapes `shapes` whose returns have the representation of `returnType`
has, in `callee.lowered` over the primitives with calls `R`, the framed simulation of
`CountedShapedReadyAt.countedRecursive` on the source states with `HeapInvariant shapes`, from
every located entry with `CountsReady 0` and `ScalarHeapReady`. The `counted` case is
`CountedShapedReadyAt.countedRecursive` with the further premise appended; the `objectTag` case is
`LocatedEntryRelation.framedObjectTagIfJoinsRecursive` or `framedObjectTagSwitchJoinsRecursive`
at both premises; the `scalarProjection` and `usizeProjection` cases are
`LocatedRecursiveWith.scalarProjectionLet` and `usizeProjectionLet`.
-/
theorem countedRecursive
    {callee : GeneratedCallee program runtime} {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails : Bool}
    {leaf : Code .impure → Prop}
    {code : Code .impure}
    (ready :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee statics.pointers cells (fun claimed => ∃ layouts, claimed = .constructor layouts)
        shapes tails leaf code)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
    (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (keeps : ({ primitives with call := R } : Runtime.Primitives).KeepsCounted)
    (guarded : ∀ code, leaf code → Runtime.setsGuarded true [] [] code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (placed :
      statics.PlacedAt callee.directContext program.input reserved rootAllocation rootMemory)
    (staticReads :
      ∀ entry ∈ statics.pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = statics.value entry.1)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestartWith (some ⟨reserved, rootMemory, default⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId
            [CountsReady 0, fun _ _ _ => True]
            (FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime { primitives with call := R } projectionIds
                continuation.callContinuation targetLocals rootAllocation 0))) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) (some (HeapInvariant shapes))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation 0))
      code (entryPremises := [CountsReady 0, ScalarHeapReady]) := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | counted ready =>
      exact LocatedRecursiveWith.append_entryPremises [ScalarHeapReady]
        (ready.countedRecursive checkedProgramInput baseContext_eq refined entries closed keeps
          guarded returnsReady allocated valueTyped filled onceReads placed staticReads restarts)
  | @objectTag _ _ _ _ _ _ alternatives _ _ layer discriminantLookup objectType claim shape
      armsReady armsRecursive =>
      obtain ⟨_, rfl⟩ := claim
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      cases route : caseAlternativesUseSwitch alternatives with
      | false =>
          exact
            LocatedEntryRelation.framedObjectTagIfJoinsRecursive slice identifier leanObjectType
              compatibility
              (callee.functionNames.objectTagLocalAbsent allocated
                (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids) identifier)
              discriminantLookup objectType
              (.of_shape slice (HeapInvariant.discriminantShape shape)) route
              (by
                intro alternative member _ _ _ _ lowering
                rw [lowering.clightJoins_eq_nil (armsReady alternative member).emitJoinPoints_eq]
                exact
                  (armsRecursive alternative member (guarded := guarded)
                      (returnsReady := returnsReady.alternative member)
                      (restarts := restarts)).mono_invariant
                    fun _ held => heapInvariant_altShapes held.1 held.2)
              keepsPreserveTarget
      | true =>
          exact
            LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive slice identifier
              leanObjectType
              (callee.functionNames.objectTagLocalAbsent allocated
                (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids) identifier)
              discriminantLookup objectType
              (.of_shape slice (HeapInvariant.discriminantShape shape)) route
              (by
                intro alternative member _ _ _ _ lowering armContinuation armCall
                rw [lowering.clightJoins_eq_nil (armsReady alternative member).emitJoinPoints_eq]
                have arm :=
                  armsRecursive alternative member (executionContinuation := armContinuation)
                    (guarded := guarded)
                    (returnsReady := returnsReady.alternative member) (restarts := restarts)
                rw [armCall] at arm
                exact arm.mono_invariant fun _ held => heapInvariant_altShapes held.1 held.2)
              keepsPreserveTarget
  | scalarProjection projectionIds_eq certificate composites_eq getters littleEndian valueShape
      typed aligned fit unclaimed _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.scalarProjectionLet (primitives := { primitives with call := R })
          certificate composites_eq getters callee.functionNames compatibility valueShape typed
          aligned fit littleEndian (List.mem_cons_of_mem _ (List.mem_singleton_self _))
          keepsLetAssign (heapInvariant_letPreserves_scalarProjection valueShape unclaimed)
          (nextRecursive (guarded := guarded) (returnsReady := returnsReady.letDecl_next)
            (restarts := restarts))
  | usizeProjection projectionIds_eq certificate composites_eq getters valueShape typed bound
      unclaimed _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.usizeProjectionLet (primitives := { primitives with call := R })
          certificate composites_eq getters callee.functionNames compatibility valueShape typed
          bound (List.mem_cons_of_mem _ (List.mem_singleton_self _)) keepsLetAssign
          (heapInvariant_letPreserves_usizeProjection valueShape unclaimed)
          (nextRecursive (guarded := guarded) (returnsReady := returnsReady.letDecl_next)
            (restarts := restarts))
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.objectProjectionLet (primitives := { primitives with call := R })
          certificate composites_eq callee.functionNames compatibility valueShape objectType
          (List.mem_cons_of_mem _ (List.mem_singleton_self _)) keepsLetAssign
          (heapInvariant_letPreserves_fieldProjection valueShape shape)
          (nextRecursive (guarded := guarded) (returnsReady := returnsReady.letDecl_next)
            (restarts := restarts))

end CountedScalarShapedReadyAt

end

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

mutual

/-- `module.validateCountedScalarShapedAtWith objectCases tails leaf profile layer getters shapes P
callee witness code`: the witness `witness` matches the body `code`: an `objectTag` node is a
`cases` whose discriminant passes the object check `objectCases` at the emitter context of
`callee` and the shape context of the node, with an object-tag layer, whose arms pass the
validator under the witnesses of their alternatives; a `value` node is a `let` that passes
`BodyProfile.checkFieldRead getters shapes`, or `BodyProfile.checkValue` and
`checkFieldProjection shapes` (an object projection), before a body that passes the validator
against its next node; a `body` node passes `BodyModule.validateCountedShapedAtWith`. The other
nodes are rejected. Every witness that `BodyModule.validateCountedShapedAtWith` passes passes this
validator too. -/
def BodyModule.validateCountedScalarShapedAtWith
    (objectCases : Direct.Context → ShapeContext → FVarId → Bool) (tails : Bool)
    (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (getters : Option (PLift (GetterMembers program))) (shapes : ShapeContext)
    (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    ShapedWitness → Code .impure → Bool
  | .body witness, code =>
      module.validateCountedShapedAtWith objectCases tails leaf profile layer shapes P callee
        (.body witness) code
  | .objectTag arms, code =>
      match code with
      | .cases (.mk _ _ discriminant alternatives) =>
          layer.isSome &&
            objectCases callee.directContext shapes discriminant &&
            BodyModule.validateCountedScalarShapedAltsAtWith objectCases tails leaf profile module
              layer getters (altShapes shapes discriminant) P callee arms alternatives.toList
      | _ => false
  | .value next, code =>
      match code with
      | .let declaration rest =>
          (profile.checkFieldRead getters shapes declaration ||
              profile.checkValue declaration && checkFieldProjection shapes declaration) &&
            BodyModule.validateCountedScalarShapedAtWith objectCases tails leaf profile module
              layer getters shapes P callee next rest
      | _ => false
  | .call _ _, _ => false
  | .rc _, _ => false
  termination_by structural witness => witness

/-- `module.validateCountedScalarShapedAltsAtWith objectCases tails leaf profile layer getters
armShapes P callee arms alternatives`: one witness of `arms` for each alternative of
`alternatives`, in order, and each passes `BodyModule.validateCountedScalarShapedAtWith` under the
witness `armShapes alternative` of its alternative. -/
def BodyModule.validateCountedScalarShapedAltsAtWith
    (objectCases : Direct.Context → ShapeContext → FVarId → Bool) (tails : Bool)
    (leaf : Code .impure → Bool)
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (getters : Option (PLift (GetterMembers program))) (armShapes : Alt .impure → ShapeContext)
    (P : List (Decl .impure)) (callee : GeneratedCallee program runtime) :
    List ShapedWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      BodyModule.validateCountedScalarShapedAtWith objectCases tails leaf profile module layer
          getters (armShapes alternative) P callee arm alternative.getCode &&
        BodyModule.validateCountedScalarShapedAltsAtWith objectCases tails leaf profile module
          layer getters armShapes P callee arms alternatives
  | _, _ => false
  termination_by structural arms => arms

end

end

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
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext}

/-- `BodyProfile.checkFieldRead` is sound for these bodies: a `let` that passes it, followed by a
certified body, is certified (`scalarProjection`, `usizeProjection`). -/
theorem BodyProfile.checkFieldRead_countedSound {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {tails : Bool} {leaf : Code .impure → Prop}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {getters : Option (PLift (GetterMembers program))}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkFieldRead getters shapes declaration = true)
    (nextReady :
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee pointers cells claims shapes tails leaf next) :
    CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
      callee pointers cells claims shapes tails leaf (.let declaration next) := by
  unfold BodyProfile.checkFieldRead at checked
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
    ⟨⟨getterMembers⟩, _⟩⟩, unclaimed⟩, value⟩ := checked
  split at value
  · rename_i wordIndex offset objectId valueShape
    split at value
    · rename_i fieldType found
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at value
      obtain ⟨⟨⟨⟨littleEndian⟩, _⟩, aligned⟩, fit⟩ := value
      exact .scalarProjection projectionIds_eq certificate composites_eq getterMembers littleEndian
        valueShape (scalarFieldTypeOf?_sound found) aligned fit unclaimed nextReady
    · cases value
  · rename_i index objectId valueShape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at value
    obtain ⟨typed, bound⟩ := value
    exact .usizeProjection projectionIds_eq certificate composites_eq getterMembers valueShape
      (isUSizeType_sound typed) bound unclaimed nextReady
  · cases value

mutual

/-- **The soundness of the validator of counted bodies with object `cases` and scalar field
reads, at every object check and every table.** For every claims predicate `claims` and object
check `objectCases` that is sound for `claims` at the emitter context of `callee`
(`objectSound`, as in `BodyModule.validateCountedShapedAtWith_sound`), a witness that passes
`BodyModule.validateCountedScalarShapedAtWith objectCases tails leaf` certifies `code` at the
tables `module.statics` and `module.cells`, `claims`, `tails` and the leaf predicate
`leaf · = true` (`CountedScalarShapedReadyAt`): an `objectTag` node by `objectSound` and
`BodyModule.validateCountedScalarShapedAltsAtWith_sound`, a `value` node by
`BodyProfile.checkFieldRead_countedSound` or, at an object projection, `fieldProjection`, a
`body` node by `BodyModule.validateCountedShapedAtWith_sound`. -/
theorem BodyModule.validateCountedScalarShapedAtWith_sound {claims : ObjectShape → Prop}
    {objectCases : Direct.Context → ShapeContext → FVarId → Bool}
    (objectSound :
      ∀ {shapes : ShapeContext} {discriminant : FVarId},
        objectCases callee.directContext shapes discriminant = true →
          ∃ (discriminantType : Expr) (claimed : ObjectShape),
            callee.directContext.localType discriminant = some discriminantType ∧
              Direct.isObjectType discriminantType = true ∧ claims claimed ∧
              ShapeImplies (shapes discriminant) (some claimed) = true)
    {shapes : ShapeContext} {tails : Bool} {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {getters : Option (PLift (GetterMembers program))} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateCountedScalarShapedAtWith objectCases tails leaf profile layer getters shapes
          P callee witness code = true →
      CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
        callee module.statics module.cells claims shapes tails (fun code => leaf code = true) code
  | .body witness, code, checked => by
      simp only [BodyModule.validateCountedScalarShapedAtWith] at checked
      exact .counted
        (BodyModule.validateCountedShapedAtWith_sound objectSound (.body witness) code checked)
  | .objectTag arms, code, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateCountedScalarShapedAtWith, Bool.and_eq_true] at checked
          obtain ⟨⟨layerSome, objectChecked⟩, armsChecked⟩ := checked
          obtain ⟨objectLayer, _⟩ := Option.isSome_iff_exists.mp layerSome
          obtain ⟨_, _, lookup, objectType, claim, shape⟩ := objectSound objectChecked
          exact .objectTag objectLayer lookup objectType claim shape
            (BodyModule.validateCountedScalarShapedAltsAtWith_sound objectSound arms alternatives
              armsChecked)
      | _ => simp [BodyModule.validateCountedScalarShapedAtWith] at checked
  | .value next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateCountedScalarShapedAtWith, Bool.or_eq_true,
            Bool.and_eq_true] at checked
          obtain ⟨readChecked | ⟨valueChecked, held⟩, nextChecked⟩ := checked
          · exact BodyProfile.checkFieldRead_countedSound readChecked
              (BodyModule.validateCountedScalarShapedAtWith_sound objectSound next rest
                nextChecked)
          · unfold checkFieldProjection at held
            split at held
            · rename_i valueShape
              simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true,
                Option.isSome_iff_exists] at valueChecked
              obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
                objectType⟩ := valueChecked
              exact .fieldProjection projectionIds_eq certificate composites_eq valueShape
                objectType held
                (BodyModule.validateCountedScalarShapedAtWith_sound objectSound next rest
                  nextChecked)
            · cases held
      | _ => simp [BodyModule.validateCountedScalarShapedAtWith] at checked
  | .call _ _, _, checked => by simp [BodyModule.validateCountedScalarShapedAtWith] at checked
  | .rc _, _, checked => by simp [BodyModule.validateCountedScalarShapedAtWith] at checked
  termination_by structural witness => witness

/-- The soundness of `BodyModule.validateCountedScalarShapedAltsAtWith`: every alternative of
`alternatives` is certified under its witness `armShapes alternative`. -/
theorem BodyModule.validateCountedScalarShapedAltsAtWith_sound {claims : ObjectShape → Prop}
    {objectCases : Direct.Context → ShapeContext → FVarId → Bool}
    (objectSound :
      ∀ {shapes : ShapeContext} {discriminant : FVarId},
        objectCases callee.directContext shapes discriminant = true →
          ∃ (discriminantType : Expr) (claimed : ObjectShape),
            callee.directContext.localType discriminant = some discriminantType ∧
              Direct.isObjectType discriminantType = true ∧ claims claimed ∧
              ShapeImplies (shapes discriminant) (some claimed) = true)
    {armShapes : Alt .impure → ShapeContext} {tails : Bool} {leaf : Code .impure → Bool}
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {getters : Option (PLift (GetterMembers program))} :
    ∀ (arms : List ShapedWitness) (alternatives : List (Alt .impure)),
      module.validateCountedScalarShapedAltsAtWith objectCases tails leaf profile layer getters
          armShapes P callee arms alternatives = true →
      ∀ alternative ∈ alternatives,
        CountedScalarShapedReadyAt certified program runtime projectionIds P primitives functions
          callee module.statics module.cells claims (armShapes alternative) tails
          (fun code => leaf code = true) alternative.getCode
  | [], [], _ => fun _ member => nomatch member
  | [], _ :: _, checked => by simp [BodyModule.validateCountedScalarShapedAltsAtWith] at checked
  | _ :: _, [], checked => by simp [BodyModule.validateCountedScalarShapedAltsAtWith] at checked
  | arm :: arms, first :: alternatives, checked => by
      simp only [BodyModule.validateCountedScalarShapedAltsAtWith, Bool.and_eq_true] at checked
      obtain ⟨firstChecked, restChecked⟩ := checked
      intro alternative member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact BodyModule.validateCountedScalarShapedAtWith_sound objectSound arm
          alternative.getCode firstChecked
      · exact BodyModule.validateCountedScalarShapedAltsAtWith_sound objectSound arms alternatives
          restChecked alternative member
  termination_by structural arms => arms

end

end

end CertiLean.CompCert.V318.Concrete.Runtime
