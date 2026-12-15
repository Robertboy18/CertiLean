/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.CoveredCheck
import CertiLean.Simulation.Concrete.Heap.CoveredImage
import CertiLean.Simulation.Concrete.Heap.CoveredObjTag

/-!
# The check of a covered body that begins with object `cases`

* `ConstructorsTagged state`: every local and every object field of a constructor object of
  `state` holds a constructor value (`ObjectTagDiscriminant`), the fact `extra` of
  `CoveredCasesReady` (`Heap/CoveredObjTag.lean`) when a caller passes constructor values. It is
  kept by writing an object field (`ConstructorsTagged.write_projection`).
* `checkCoveredCases context call budget owned shaped fuel code`: a tree of object `cases` on
  locals of `shaped` of object type and of `let`s of object fields (`oproj`) of object type, whose
  destinations join `shaped`, whose alternatives emit no join points, with bodies that pass
  `checkCoveredBody` on `owned` within `budget`. The locals are compared by the UTF-8 bytes of
  their names (`Utf8.FVarId.bytesBEq`). Linear in the nodes of the body.
* `CoveredCasesReady.of_check`: at the premises of `checkCoveredBody_sound`, a body that passes
  `checkCoveredCases` is `CoveredCasesReady` on `owned` from `finalHeadroom + budget` to
  `finalHeadroom` at every fact `extra` under which each local of object type holds a constructor
  value and which an object field read keeps, for every final headroom and frame.
* `checkCoveredCases_sound`: `CoveredCasesReady.of_check` at the fact `ConstructorsTagged`.
* `ConstructorsTagged.of_imageArguments`: the state bound to arguments placed by a heap image
  whose boxed scalars, among the arguments and the object fields, are below `2 ^ 32`.
* `CoveredModule.casesReturning_of_imageArguments`: a body that begins with object `cases` at
  the fact `ConstructorsTagged`, called on placed arguments from the top level,
  is matched by the call of its generated function, the analogue of
  `CoveredModule.returning_of_imageArguments` (claim level 1, all programs).
-/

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
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- Every local of `state` and every object field of a constructor object of its heap holds a
constructor value (`ObjectTagDiscriminant`). -/
structure ConstructorsTagged (state : CertiLean.Runtime.State) : Prop where
  /-- Every local holds a constructor value. -/
  locals : ∀ ⦃fvarId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄,
    state.read fvarId = some value → ObjectTagDiscriminant state value
  /-- Every object field of a constructor object holds a constructor value. -/
  fields : ∀ ⦃address : CertiLean.Runtime.Address⦄ ⦃object : CertiLean.Runtime.HeapObject⦄
      ⦃objectFields : List CertiLean.Runtime.Value⦄ ⦃usizeFields : List UInt64⦄
      ⦃scalarBytes : List UInt8⦄,
    state.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ value ∈ objectFields, ObjectTagDiscriminant state value

/-- A constructor value stays one in a state with the same heap. -/
theorem ObjectTagDiscriminant.of_heap_eq {state state' : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (heap_eq : state'.heap = state.heap)
    (tagged : ObjectTagDiscriminant state value) : ObjectTagDiscriminant state' value := by
  cases tagged with
  | tagged payload fits => exact .tagged payload fits
  | heap address object lookup objectFields usizeFields scalarBytes constructor =>
      exact .heap address object (heap_eq ▸ lookup) objectFields usizeFields scalarBytes
        constructor

/-- Writing a constructor value to a local keeps `ConstructorsTagged`. -/
theorem ConstructorsTagged.write {state : CertiLean.Runtime.State} {written : FVarId}
    {value : CertiLean.Runtime.Value} (tagged : ConstructorsTagged state)
    (valueTagged : ObjectTagDiscriminant state value) :
    ConstructorsTagged (state.write written value) where
  locals fvarId found read := by
    rw [CertiLean.Runtime.State.read_write] at read
    split at read
    · cases read
      exact valueTagged.of_heap_eq (by rfl)
    · exact (tagged.locals read).of_heap_eq (by rfl)
  fields _ _ _ _ _ lookup constructor value member :=
    (tagged.fields lookup constructor value member).of_heap_eq (by rfl)

/-- Writing an object field read by a projection keeps `ConstructorsTagged`. -/
theorem ConstructorsTagged.write_projection {state : CertiLean.Runtime.State}
    {written : FVarId} {index : Nat} {object result : CertiLean.Runtime.Value}
    (tagged : ConstructorsTagged state)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ConstructorsTagged (state.write written result) := by
  cases projection with
  | constructor lookup payload field =>
      exact tagged.write (tagged.fields lookup payload _ (List.mem_of_getElem? field))

/-- Binding constructor values to parameters keeps `ConstructorsTagged`. -/
theorem ConstructorsTagged.bindParams {primitives : CertiLean.Runtime.Primitives} :
    ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
      {state entryState : CertiLean.Runtime.State},
      CertiLean.bindParams (Runtime.model primitives) params arguments state =
        some entryState →
      (∀ argument ∈ arguments, ObjectTagDiscriminant state argument) →
      ConstructorsTagged state → ConstructorsTagged entryState
  | [], [], _, _, bound, _, tagged => by
      simp only [CertiLean.bindParams] at bound
      cases bound
      exact tagged
  | [], _ :: _, _, _, bound, _, _ => by simp [CertiLean.bindParams] at bound
  | _ :: _, [], _, _, bound, _, _ => by simp [CertiLean.bindParams] at bound
  | _ :: _, _ :: _, _, _, bound, arguments, tagged => by
      simp only [CertiLean.bindParams] at bound
      exact ConstructorsTagged.bindParams bound
        (fun argument member =>
          (arguments argument (List.mem_cons_of_mem _ member)).of_heap_eq (by rfl))
        (tagged.write (arguments _ List.mem_cons_self))

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- The check of a covered body after a tree of object `cases`: a `cases` on a local of `shaped`
whose type is an object type and whose alternatives emit no join points and pass the check, a
`let` of an object field of object type to a local not in `owned`, added to `shaped`, before a
body that passes the check, or a body that passes `checkCoveredBody` on `owned` within
`budget`, with at most `fuel` nested nodes. The locals are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def checkCoveredCases (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget : Nat) (owned shaped : List FVarId) : Nat → Code .impure → Bool
  | 0, _ => false
  | fuel + 1, code =>
      (match code with
        | .cases (.mk _ _ discriminant ⟨alternatives⟩) =>
            shaped.elem discriminant &&
              (match context.localType discriminant with
                | some type => Direct.isObjectType type
                | none => false) &&
              alternatives.all fun alternative =>
                (match Direct.emitJoinPoints context alternative.getCode with
                  | .ok [] => true
                  | _ => false) &&
                  checkCoveredCases context call budget owned shaped fuel alternative.getCode
        | .let declaration next =>
            !(owned.elem declaration.fvarId) &&
              (match declaration.value with
                | .oproj _ _ => Direct.isObjectType declaration.type
                | _ => false) &&
              checkCoveredCases context call budget owned (declaration.fvarId :: shaped) fuel next
        | _ => false) ||
        checkCoveredBody context call (fuel + 1) budget owned code

/-- A body that passes `checkCoveredCases` in its direct context, at the premises of
`checkCoveredBody_sound`, is `CoveredCasesReady` on `owned` from `finalHeadroom + budget` to
`finalHeadroom` at every fact `extra` under which each local of object type holds a constructor
value (`localsTagged`) and which an object field read keeps (`keep`), for every final headroom:
each `cases` of the tree is `CoveredCasesReady.objectCases` (its discriminant has object type),
each field read is `CoveredCasesReady.projection`, and each body is covered by
`checkCoveredBody_sound`. -/
theorem CoveredCasesReady.of_check {extra : CertiLean.Runtime.State → Prop}
    (localsTagged : ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃x : FVarId⦄
      ⦃value : CertiLean.Runtime.Value⦄ ⦃type : Expr⦄, extra state →
        state.read x = some value → directContext.localType x = some type →
          Direct.isObjectType type = true → ObjectTagDiscriminant state value)
    (keep : ∀ ⦃state : CertiLean.Runtime.State⦄ ⦃written : FVarId⦄ ⦃index : Nat⦄
      ⦃object result : CertiLean.Runtime.Value⦄, extra state →
        CertiLean.Runtime.ObjectProjection index object state state result →
          extra (state.write written result))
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
    {budget : Nat} {owned shaped : List FVarId} :
    ∀ {fuel : Nat} {code : Code .impure},
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredCases directContext call budget owned shaped fuel code = true →
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom (finalHeadroom + budget) owned extra code
  | 0, _, _, checked => by simp [checkCoveredCases] at checked
  | fuel + 1, code, ready, checked => by
      simp only [checkCoveredCases, Bool.or_eq_true] at checked
      rcases checked with casesChecked | bodyChecked
      · split at casesChecked
        · rename_i typeName resultType discriminant alternatives
          simp only [Bool.and_eq_true, List.all_eq_true] at casesChecked
          obtain ⟨⟨_, typeChecked⟩, armsChecked⟩ := casesChecked
          have armsReady : ∀ alternative ∈ alternatives,
              CoveredCasesReady certified program runtime projectionIds primitives directContext
                returnType caller signatures frame finalHeadroom (finalHeadroom + budget) owned
                extra alternative.getCode := by
            intro alternative inAlternatives
            cases ready with
            | cases alternativesReady =>
              have codeReady :
                  ReturnTypeReadiness.CodeReady directContext returnType alternative.getCode := by
                cases alternativesReady alternative inAlternatives with
                | constructor hcode => exact hcode
                | default hcode => exact hcode
              exact CoveredCasesReady.of_check localsTagged keep includes decrementRefinement
                incrementHeader decrementHeader lets literals constructors calls finalHeadroom
                codeReady (armsChecked alternative inAlternatives).2
          have joinPoints : ∀ alternative ∈ alternatives,
              Direct.emitJoinPoints directContext alternative.getCode = .ok [] := by
            intro alternative inAlternatives
            have empty := (armsChecked alternative inAlternatives).1
            split at empty
            · assumption
            · cases empty
          split at typeChecked
          · rename_i type lookup
            exact .objectCases lookup typeChecked
              (fun _ _ held read => localsTagged held read lookup typeChecked) joinPoints
              armsReady
          · cases typeChecked
        · rename_i declaration next
          simp only [Bool.and_eq_true] at casesChecked
          obtain ⟨⟨notOwned, projected⟩, nextChecked⟩ := casesChecked
          have fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name := by
            intro other member same
            have same : other = declaration.fvarId := congrArg FVarId.mk same
            subst same
            simp at notOwned
            exact notOwned member
          split at projected
          · rename_i index objectId valueShape
            exact .projection lets.1 lets.2.1 lets.2.2.1 valueShape projected fresh
              (fun held _ projection => keep held projection)
              (CoveredCasesReady.of_check (shaped := declaration.fvarId :: shaped) localsTagged
                keep includes decrementRefinement incrementHeader decrementHeader lets literals
                constructors calls finalHeadroom ready.letDecl_next nextChecked)
          · cases projected
        · cases casesChecked
      · exact .covered (checkCoveredBody_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom ready bodyChecked)

/-- A body that passes `checkCoveredCases` in its direct context, at the premises of
`checkCoveredBody_sound`, is `CoveredCasesReady` on `owned` from `finalHeadroom + budget` to
`finalHeadroom` at the fact `ConstructorsTagged`, for every final headroom:
`CoveredCasesReady.of_check` at that fact, whose locals hold constructor values and which an
object field read keeps (`ConstructorsTagged.write_projection`). -/
theorem checkCoveredCases_sound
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
    {budget : Nat} {owned shaped : List FVarId} :
    ∀ {fuel : Nat} {code : Code .impure},
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredCases directContext call budget owned shaped fuel code = true →
      CoveredCasesReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom (finalHeadroom + budget) owned
        ConstructorsTagged code :=
  CoveredCasesReady.of_check (fun _ _ _ _ held read _ _ => held.locals read)
    (fun _ _ _ _ _ held projection => held.write_projection projection) includes
    decrementRefinement incrementHeader decrementHeader lets literals constructors calls
    finalHeadroom

end ByteComparisons

section Images

open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (Entry ImageUnshared)

/-- Every object of the state after allocating `image` from `state` has the source values of image
values as its synchronous children, whose boxed scalars are below `2 ^ 32`, when every object of
`state` has such children and every boxed scalar among the object fields of `image` is below
`2 ^ 32` (`fieldsFit`). -/
theorem HeapImage.sourceFrom_tagsFit :
    ∀ (image : HeapImage) (state : CertiLean.Runtime.State),
      (∀ object ∈ image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size) →
      (∀ address object, state.heap address = some object →
        ∃ fields : List ImageValue,
          object.payload.synchronousChildren? = some (fields.map ImageValue.source) ∧
            ∀ payload, ImageValue.tagged payload ∈ fields → payload < UInt32.size) →
      ∀ address object, (HeapImage.sourceFrom state image).heap address = some object →
        ∃ fields : List ImageValue,
          object.payload.synchronousChildren? = some (fields.map ImageValue.source) ∧
            ∀ payload, ImageValue.tagged payload ∈ fields → payload < UInt32.size
  | [], _, _, objects => objects
  | object :: rest, state, fieldsFit, objects =>
      HeapImage.sourceFrom_tagsFit rest _
        (fun other member => fieldsFit other (List.mem_cons_of_mem _ member))
        fun address candidate lookup => by
          by_cases fresh : address = state.next
          · subst fresh
            rw [CertiLean.Runtime.State.allocateConstructor_lookup] at lookup
            cases lookup
            exact ⟨object.objectFields, rfl, fieldsFit object List.mem_cons_self⟩
          · have old : (state.allocateConstructor object.info
                (object.objectFields.map ImageValue.source)).1.heap address =
                  state.heap address :=
              CertiLean.Runtime.Heap.insert_other _ _ _ _ fresh
            rw [old] at lookup
            exact objects address candidate lookup

/-- The state bound from the source state of a heap image to arguments placed by the image is
`ConstructorsTagged` when every boxed scalar among the arguments (`fits`) and among the object
fields of the image (`fieldsFit`) is below `2 ^ 32`: every object of the image is a constructor
(`HeapImage.sourceFrom_heap`), a reference names a present object
(`HeapImage.source_childrenPresent`, `HeapImage.source_isSome`), and binding keeps the heap. -/
theorem ConstructorsTagged.of_imageArguments {params : List (Param .impure)}
    (inputs : ImageArguments) {entryState : CertiLean.Runtime.State}
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (binding :
      CertiLean.bindParams (Runtime.model primitives) params inputs.sources
        (Source.Model.enter inputs.image.source) = some entryState) :
    ConstructorsTagged entryState := by
  have constructor : ∀ address object, inputs.image.source.heap address = some object →
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes :=
    HeapImage.sourceFrom_heap
      (P := fun object => ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes)
      (fun _ _ => ⟨_, _, _, rfl⟩) inputs.image _ (fun _ _ lookup => by cases lookup)
  have tagged : ∀ value : ImageValue,
      (∀ payload, value = .tagged payload → payload < UInt32.size) →
      (∀ address, value.source = .heap address → (inputs.image.source.heap address).isSome) →
        ObjectTagDiscriminant (Source.Model.enter inputs.image.source) value.source := by
    intro value small present
    cases value with
    | tagged payload => exact .tagged payload (small payload rfl)
    | ref index =>
        obtain ⟨object, lookup⟩ := Option.isSome_iff_exists.mp (present index rfl)
        obtain ⟨objectFields, usizeFields, scalarBytes, payload⟩ := constructor _ _ lookup
        exact .heap index object lookup objectFields usizeFields scalarBytes payload
  refine ConstructorsTagged.bindParams binding ?_
    { locals := fun _ _ read =>
        absurd (read.symm.trans (rfl : _ = none)) (Option.some_ne_none _)
      fields := ?_ }
  · intro argument member
    obtain ⟨value, valueMember, rfl⟩ := List.mem_map.mp member
    exact tagged value (fun payload same => by subst same; exact fits payload valueMember)
      (fun _ same => HeapImage.source_isSome (inputs.valuesWellFormed _ valueMember) same)
  · intro address object objectFields usizeFields scalarBytes lookup payload value member
    obtain ⟨fields, children, small⟩ :=
      HeapImage.sourceFrom_tagsFit inputs.image _ fieldsFit
        (fun _ _ lookup => by cases lookup) address object lookup
    obtain ⟨present, presentChildren, allPresent⟩ :=
      HeapImage.source_childrenPresent inputs.wellFormed address object lookup
    rw [payload] at children presentChildren
    simp only [CertiLean.Runtime.Payload.synchronousChildren?, Option.some.injEq]
      at children presentChildren
    subst children
    subst presentChildren
    obtain ⟨field, fieldMember, rfl⟩ := List.mem_map.mp member
    exact tagged field (fun payload same => by subst same; exact small payload fieldMember)
      (fun _ same => by
        have presentField := allPresent _ member
        rw [same] at presentField
        exact presentField)

/--
**A body that begins with object `cases` returns at the top level on placed arguments (claim
level 1, all programs).** For a covered module `P` (`CoveredModule`) and a generated callee `top`
at the premises of `CoveredModule.casesCallReturn`, whose body is `CoveredCasesReady` at the fact
`ConstructorsTagged`: for arguments placed by a heap image (`ImageArguments`) of the parameter
types (`typed`), whose boxed scalars are below `2 ^ 32` (`fits`), as are those among the object
fields of the image (`fieldsFit`), whose owned
arguments share no object with each other or with the object fields of the image (`unshared`),
cast to the parameter types of the generated function (`casted`), and every headroom with
`1 + (headroom + cost) < 2 ^ 31`, some world carries the `HeapBoundary` of the source state of
the image in the placed memory, and every closed call of `P` of the name of `top` on the source
arguments is matched, at every call continuation, by the call of the generated function: it
steps to a state that returns a value related to the source result in a world extending the
first. As `CoveredModule.returning_of_imageArguments`, with `CoveredModule.casesCallReturn` and
the entry fact `ConstructorsTagged.of_imageArguments`.
-/
theorem CoveredModule.casesReturning_of_imageArguments
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    (top : GeneratedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (layer : ObjectTagLayer program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (distinct : (top.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {cost : Nat}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredCasesReady certified program runtime projectionIds primitives top.directContext
          top.declaration.type top.lowered.function signatures frame headroom (headroom + cost)
          (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
            (top.declaration.params.toList.map (·.fvarId)))
          ConstructorsTagged top.code)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (fits : ∀ payload, ImageValue.tagged payload ∈ inputs.values → payload < UInt32.size)
    (fieldsFit :
      ∀ object ∈ inputs.image, ∀ payload,
        ImageValue.tagged payload ∈ object.objectFields → payload < UInt32.size)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd) (inputs.targets initialMemory)) :
    ∃ allocation,
      HeapBoundary projectionIds (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (inputs.targets initialMemory) continuation
                    (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  CountedClightCallReturn.returning_of_imageArguments inputs initialMemory room
    (fun call => module.casesCallReturn (frame := []) top baseContext_eq layer unique notPrimitive
        distinct ready call typed (by rw [List.append_nil]; exact inputs.entry unshared)
        ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
        (fun _ binding => ConstructorsTagged.of_imageArguments inputs fits fieldsFit binding)
        headroom room) casted

end Images

end CertiLean.CompCert.V318.Concrete.Runtime
