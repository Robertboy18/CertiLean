/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Shaped
public import CertiLean.Simulation.Concrete.Body.ObjectCasesHeaders
public import CertiLean.Simulation.Concrete.Heap.Header.Shape
public import CertiLean.Simulation.Concrete.Heap.Header.Steps

/-!
# The header tags of the objects other than constructors on the counted shaped routes

The counted shaped routes (`SelfTailCallee.countedShapedCallRefinesAt`) run under the entry
premise `WithCounts 0 good` for every predicate `good` with the laws of the contract line.
This module shows that `OtherHeaders`, the header tag relation of every heap object that is not
a constructor, can be added to every such `good`:

* `KeepsIncrementZero.and`, `KeepsReplaceStore.and`, `KeepsPreserveTarget.and`,
  `KeepsLetAssign.and`, `KeepsJump.and`: two predicates with one of these laws keep it together
  (`TieKeeps.and` is the same for the laws of `TieKeeps`);
* `SelfTailCallee.countedShapedOnCallRefinesAt_mpzTiedHeaders`: the contract claim of a counted
  self tail recursive body with object `cases` on discriminants of every shape other than `live`,
  at the tie of a framed ghost and `OtherHeaders`, so the call keeps the header relation of every
  heap object from the caller to the return, and
  `SelfTailCallee.countedShapedCallRefinesAt_mpzTiedHeaders`, the same at the constructor shapes;
* `SelfTailCallee.countedShapedCallRefinesAt_validateHeaders`: the same claim for every body whose
  witness passes `BodyModule.validateCountedShapedOnWith checkObjectCasesHeaders`, the validator
  that accepts an object `cases` on a discriminant of every shape other than `live`;
* `ObjectTagCalleeRuns.of_shapeHeaders`: the run of the `lean_obj_tag` callee on a discriminant
  of every shape other than `live` under the entry premise `WithCounts headroom good`, for every
  `good` that gives `OtherHeaders`.

Every result holds for every program, every ghost, every world, every memory and every heap.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- Two predicates that survive a source increment by `n ≤ LEAN_RC_INC_MAX` and its target
effect (`KeepsIncrementZero`) survive it together. -/
theorem KeepsIncrementZero.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsIncrementZero first) (keepsSecond : KeepsIncrementZero second) :
    KeepsIncrementZero fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation fits increment target both =>
    ⟨keepsFirst relation fits increment target both.1,
      keepsSecond relation fits increment target both.2⟩

/-- Two predicates that survive the replacement of a heap object by a constructor object with
the same count and a store at byte 4 or above into its block (`KeepsReplaceStore`) survive it
together. -/
theorem KeepsReplaceStore.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsReplaceStore first) (keepsSecond : KeepsReplaceStore second) :
    KeepsReplaceStore fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation found references payload offset stored both =>
    ⟨keepsFirst relation found references payload offset stored both.1,
      keepsSecond relation found references payload offset stored both.2⟩

/-- Two predicates that survive target-only activity that keeps every existing block
(`KeepsPreserveTarget`) survive it together. -/
theorem KeepsPreserveTarget.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsPreserveTarget first) (keepsSecond : KeepsPreserveTarget second) :
    KeepsPreserveTarget fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation extension preservation both =>
    ⟨keepsFirst relation extension preservation both.1,
      keepsSecond relation extension preservation both.2⟩

/-- Two predicates that survive a `let` run as a call that keeps every existing block, followed
by the assignment of a local block (`KeepsLetAssign`), survive it together. -/
theorem KeepsLetAssign.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsLetAssign first) (keepsSecond : KeepsLetAssign second) :
    KeepsLetAssign fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation laterRelation heap_eq extension preservation lookup assignment both =>
    ⟨keepsFirst relation laterRelation heap_eq extension preservation lookup assignment both.1,
      keepsSecond relation laterRelation heap_eq extension preservation lookup assignment both.2⟩

/-- Two predicates that survive a step that keeps the heap and the blocks of its objects
(`KeepsJump`) survive it together. -/
theorem KeepsJump.and
    {first second : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keepsFirst : KeepsJump first) (keepsSecond : KeepsJump second) :
    KeepsJump fun allocation state memory =>
      first allocation state memory ∧ second allocation state memory :=
  fun relation heap_eq extension agrees both =>
    ⟨keepsFirst relation heap_eq extension agrees both.1,
      keepsSecond relation heap_eq extension agrees both.2⟩

namespace ObjectTagCalleeRuns

/-- **The callee runs on a discriminant of every shape other than `live` under the counted entry
premise.** When `good` gives `OtherHeaders` and the shape context claims for `discriminant` a
shape that implies a shape `claimed` other than `live`, the `lean_obj_tag` callee runs on
`discriminant` at every entry with `WithCounts headroom good`, on the states of the heap-shape
invariant (`of_others` at `HeapInvariant.headerDiscriminants`). -/
theorem of_shapeHeaders {program : CheckedProgram} {base : Runtime.Interface}
    {ids : GeneratedMain.InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext} {discriminant : Lean.FVarId}
    {claimed : CertiLean.Simulation.Concrete.Heap.ObjectShape} {headroom : Nat}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (others : ∀ allocation state memory, good allocation state memory →
      OtherHeaders allocation.embedding state.heap memory)
    (notLive : claimed ≠ .live)
    (shape :
      CertiLean.Simulation.Concrete.Heap.ShapeImplies (shapes discriminant) (some claimed) =
        true) :
    ObjectTagCalleeRuns program base ids projectionIds
      (CertiLean.Simulation.Concrete.Heap.HeapInvariant shapes) [WithCounts headroom good]
      discriminant :=
  of_others slice (List.mem_singleton_self _) (fun _ _ _ held => others _ _ _ held.2)
    (CertiLean.Simulation.Concrete.Heap.HeapInvariant.headerDiscriminants shape notLive)

end ObjectTagCalleeRuns

section ContractShaped

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : CertiLean.Runtime.Primitives}

/--
**The contract claim of a counted self tail recursive body with object `cases` on discriminants
of every shape other than `live`, at the tie of a framed ghost and the header tags of the objects
other than constructors (compiler IR → C refinement).**
`SelfTailCallee.countedShapedOnCallRefinesAt` at `good := MpzTied ghost entry ∧ OtherHeaders` for
a framed ghost `ghost` and every entry world `entry`, at every function map `functions` that does
not map the declaration (`unmapped`) and whose calls refine under the same premise (`refined`),
for a body certified by `CountedShapedReadyOn … claims true` at every claim predicate `claims`
that claims no `live` shape (`notLive`): the laws of the tie
(`SelfTailCallee.countedShapedCallRefinesAt_mpzTied`) and of `OtherHeaders`
(`OtherHeaders.tieKeeps`, `.keepsIncrementZero`, `.keepsReplaceStore`, `.keepsPreserveTarget`,
`.keepsLetAssign`, `.keepsJump`) hold together (`TieKeeps.and` and the `and` laws of this module),
both read only the heap, and the `lean_obj_tag` callee runs on every claimed discriminant
(`ObjectTagCalleeRuns.of_shapeHeaders`). So from every caller world and memory with the counts,
the tie and `OtherHeaders`, the call returns at a world and memory with all three.
-/
theorem SelfTailCallee.countedShapedOnCallRefinesAt_mpzTiedHeaders
    (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {functions : Name → Option Clight.Function}
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineAt
            (WithCounts 0 fun allocation state memory =>
              MpzTied ghost entry allocation state memory ∧
                OtherHeaders allocation.embedding state.heap memory)
            program runtime projectionIds [f.callee.declaration] functions R)
    (unmapped : functions f.callee.declaration.name = none)
    {claims : ObjectShape → Prop} (notLive : ∀ claimed, claims claimed → claimed ≠ .live)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyOn certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions
        f.callee claims (signature.locals f.callee.declaration.name) true
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) f.callee.code) :
    ShapedCallRefinesAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      program runtime projectionIds primitives (signature.locals f.callee.declaration.name)
      f.callee.lowered.function f.callee.declaration f.callee.code :=
  f.countedShapedOnCallRefinesAt checkedProgramInput baseContext_eq literal boxing primitiveShaped
    primitiveCalls module ((framed.keeps projectionIds entry).and (OtherHeaders.tieKeeps _))
    (KeepsIncrementZero.and (framed.keepsIncrementZero entry) OtherHeaders.keepsIncrementZero)
    (KeepsReplaceStore.and (framed.keepsReplaceStore entry) OtherHeaders.keepsReplaceStore)
    (KeepsPreserveTarget.and (framed.keepsPreserveTarget entry) OtherHeaders.keepsPreserveTarget)
    (KeepsLetAssign.and (framed.keepsLetAssign entry) OtherHeaders.keepsLetAssign)
    (KeepsJump.and (framed.keepsJump entry) OtherHeaders.keepsJump) (fun _ _ _ _ both => both)
    refined unmapped
    (fun slice claim shape =>
      .of_shapeHeaders slice (fun _ _ _ held => held.2) (notLive _ claim) shape)
    ready

/--
**The contract claim of a counted self tail recursive body with object `cases`, at the tie of a
framed ghost and the header tags of the objects other than constructors (compiler IR → C refinement).**
`SelfTailCallee.countedShapedOnCallRefinesAt_mpzTiedHeaders` at the constructor claims, none of
which is `live`, and the empty function map (`CallsRefineAt.of_eq_none`). So from every caller
world and memory with the counts, the tie and `OtherHeaders`, the call returns at a world and memory
with all three.
-/
theorem SelfTailCallee.countedShapedCallRefinesAt_mpzTiedHeaders
    (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) (fun _ => none)
        f.callee (signature.locals f.callee.declaration.name) true
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) f.callee.code) :
    ShapedCallRefinesAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      program runtime projectionIds primitives (signature.locals f.callee.declaration.name)
      f.callee.lowered.function f.callee.declaration f.callee.code :=
  f.countedShapedOnCallRefinesAt_mpzTiedHeaders checkedProgramInput baseContext_eq literal boxing
    primitiveShaped primitiveCalls module framed entry
    (fun _ _ => CallsRefineAt.of_eq_none fun _ _ _ _ _ _ => rfl) rfl
    (fun _ claim => by obtain ⟨_, rfl⟩ := claim; intro constructor_eq; cases constructor_eq) ready

/--
**The contract claim of a counted self tail recursive body whose object `cases` pass
`checkObjectCasesHeaders`, at the tie of a framed ghost and the header tags of the objects other
than constructors (compiler IR → C refinement).** For every function map `functions` that does not map the
declaration (`unmapped`) and whose calls refine under the same premise (`refined`), call table
`table` over `functions`, profile `profile`, object-tag layer `layer` and witness `witness` that
passes `BodyModule.validateCountedShapedOnWith checkObjectCasesHeaders true` with the leaf check
`ContractLine.checkCounted excluded checked` at the parameter shapes of the declaration under
`signature` (`validated`), where the discriminant of an object `cases` may have every shape other
than `live` (a constructor, a tree, a value with known fields), not only the constructor and tree
shapes of `checkObjectCases`: `SelfTailCallee.countedShapedOnCallRefinesAt_mpzTiedHeaders` at the
claims `(· ≠ .live)`, on the body certified by `BodyModule.validateCountedShapedOnWith_sound` at
`checkObjectCasesHeaders_sound`.

`OtherHeaders` is assumed at the caller's memory, beside the counts and the tie: it is a premise
of the claim `ShapedCallRefinesAt (WithCounts 0 …)`, and the call keeps it to the return. It
holds at the empty heap (`EmbeddedHeaderHeapRelation.empty`) and at every heap of constructors,
closures with a tag below 256 and big numbers tied by a headed ghost
(`EmbeddedHeaderHeapRelation.ofTies`), each by `EmbeddedHeaderHeapRelation.others`, and it
survives the allocation of a constructor (`OtherHeaders.allocateConstructor`) and of every object
whose new block holds its tag (`OtherHeaders.allocate`; a string by
`HeaderTagRelation.stringAllocation`, a big number by `HeaderTagRelation.ofMpzHeader`).
-/
theorem SelfTailCallee.countedShapedCallRefinesAt_validateHeaders
    (f : SelfTailCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal : CertiLean.Runtime.LiteralRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      RuntimeLimits.lean64)
    (boxing : CertiLean.Runtime.BoxingRefinement
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
    (primitiveShaped : CallsShaped [f.callee.declaration] signature
      (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call)
    (primitiveCalls : ∀ arguments state finalState result,
      ¬ (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
        f.callee.declaration.name arguments state finalState result)
    (module : ModuleShaped [f.callee.declaration] signature)
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {functions : Name → Option Clight.Function} {table : BodyModule program functions}
    (refined :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
            [f.callee.declaration]
            (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
          CallsRefineAt
            (WithCounts 0 fun allocation state memory =>
              MpzTied ghost entry allocation state memory ∧
                OtherHeaders allocation.embedding state.heap memory)
            program runtime projectionIds [f.callee.declaration] functions R)
    (unmapped : functions f.callee.declaration.name = none)
    {excluded : List Name} {checked : List (Decl .impure)}
    {profile :
      BodyProfile program runtime projectionIds runtimeHeader
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration]))}
    {layer : Option (ObjectTagLayer program runtime)} {witness : ShapedWitness}
    (validated :
      table.validateCountedShapedOnWith checkObjectCasesHeaders true
          (ContractLine.checkCounted excluded checked) profile layer
          (signature.locals f.callee.declaration.name) [f.callee.declaration] f.callee witness
          f.callee.code = true) :
    ShapedCallRefinesAt
      (WithCounts 0 fun allocation state memory =>
        MpzTied ghost entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      program runtime projectionIds primitives (signature.locals f.callee.declaration.name)
      f.callee.lowered.function f.callee.declaration f.callee.code :=
  f.countedShapedOnCallRefinesAt_mpzTiedHeaders checkedProgramInput baseContext_eq literal boxing
    primitiveShaped primitiveCalls module framed entry refined unmapped (fun _ notLive => notLive)
    (BodyModule.validateCountedShapedOnWith_sound checkObjectCasesHeaders_sound witness
      f.callee.code validated)

/-- A body certified at the claim predicate `claims` is certified at every claim predicate
`claims'` that `claims` implies: each object `cases` keeps its claimed shape. -/
theorem CountedShapedReadyOn.imp_claims {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions : Lean.Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    {claims claims' : CertiLean.Simulation.Concrete.Heap.ObjectShape → Prop}
    (implies : ∀ claimed, claims claimed → claims' claimed)
    {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext} {tails : Bool}
    {leaf : Lean.Compiler.LCNF.Code .impure → Prop} {code : Lean.Compiler.LCNF.Code .impure}
    (ready :
      CountedShapedReadyOn certified program runtime projectionIds P primitives functions callee
        claims shapes tails leaf code) :
    CountedShapedReadyOn certified program runtime projectionIds P primitives functions callee
      claims' shapes tails leaf code := by
  induction ready with
  | body ready lined => exact .body ready lined
  | objectTag layer discriminantLookup objectType claim shape _ armsReady =>
      exact .objectTag layer discriminantLookup objectType (implies _ claim) shape armsReady
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape _
      nextReady =>
      exact .fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape
        nextReady

/-- Every body of `CountedShapedReadyWith` (the constructor claims) is a body of
`CountedShapedReadyOn … (· ≠ .live)`, the claims of `countedShapedOnCallRefinesAt_mpzTiedHeaders`:
a constructor shape is not `live`. -/
theorem CountedShapedReadyWith.notLive {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions : Lean.Name → Option Clight.Function} {callee : GeneratedCallee program runtime}
    {shapes : CertiLean.Simulation.Concrete.Heap.ShapeContext} {tails : Bool}
    {leaf : Lean.Compiler.LCNF.Code .impure → Prop} {code : Lean.Compiler.LCNF.Code .impure}
    (ready :
      CountedShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails leaf code) :
    CountedShapedReadyOn certified program runtime projectionIds P primitives functions callee
      (· ≠ .live) shapes tails leaf code :=
  ready.imp_claims fun _ claim => by
    obtain ⟨_, rfl⟩ := claim
    intro constructor_eq
    cases constructor_eq

end ContractShaped

end CertiLean.CompCert.V318.Concrete.Runtime
