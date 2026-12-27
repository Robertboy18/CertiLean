/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.ObjTagRun
public import CertiLean.Simulation.Concrete.Heap.Boundary
public import CertiLean.Simulation.Concrete.Heap.Header.Steps

/-!
# The entry facts of a kinded closure call

A closure call whose callee cases on a parameter of any object kind (a `kinded` parameter of
`ClosureCasesReadyOn.closureCountedCallRunToOn`) asks two things of its caller: each argument at
a kinded parameter is `Value.ObjectCaseTagBounded`, and every heap object other than a
constructor has its tag in its header (`OtherHeaders`). This module derives both from facts that
the generated code's entry and its shape checker already carry, for every program.

A tagged payload is bounded only below `UInt32.size`. The bound is needed: `lean_obj_tag` returns
`unsigned`, so a boxed natural `2^32` or above is read modulo `2^32`. A well-typed object argument
need not meet it (a boxed `Nat` below `smallNatBound lean64` is a live value), so typing alone
does not give the premise.

* `ObjectTagDiscriminant.caseTagBounded`: a constructor value is bounded.
* `ObjectShape.caseBounded`, `ObjectShape.Holds.caseTagBounded`: every value of a shape other
  than `live` (constructor, tree, fields and tree-at shapes) is bounded; the `fields` shape allows
  a heap object of any kind.
* `kindsShaped`, `ParametersShaped.caseTagBounded`: the arguments at the parameters that
  `kinded` selects are bounded when they have the parameter shapes (`ParametersShaped`) and the
  shape context claims a shape other than `live` for each kinded parameter (`kindsShaped`, a
  decidable check). The shape checker carries `ParametersShaped` through every checked call
  (`ArgumentsShaped`, `CallsShaped`).
* `OtherHeaders.of_constructors`, `HeapImage.source_constructors`, `HeapImage.otherHeaders`: a
  heap of constructors only has `OtherHeaders` in every memory, so the source heap of every heap
  image (the entry state that places the arguments, `HeapBoundary.of_heapImage`) has it.

* `otherHeadersAt`, `ClosureCasesReadyOn.closureCountedCallRunToShaped`: the counted call of
  `ClosureCasesReadyOn.closureCountedCallRunToOn` with its two premises derived: `kinds` from the
  parameter shapes, and `others` from the caller world, which meets `OtherHeaders` as the first
  further entry premise; `OtherHeaders` is carried through the steps of the body by its laws
  (`OtherHeaders.keepsPreserveTarget` and the others) and through the closure applications by
  the contract at the further premises.

Not proved here: that a call keeps `OtherHeaders` after it returns (the call relates the final
worlds by no further fact), so a caller that cases on any kind after a call must obtain it again.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- A constructor value (`ObjectTagDiscriminant`) has a case tag that `lean_obj_tag` reads. -/
theorem ObjectTagDiscriminant.caseTagBounded {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value} (discriminant : ObjectTagDiscriminant state value) :
    value.ObjectCaseTagBounded := by
  cases discriminant with
  | tagged payload fits => exact .tagged payload fits
  | heap address => exact .heap address

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Simulation.Concrete.Heap

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime (ParametersTyped keptArguments)

/-- `shape.caseBounded`: every value of the shape has a case tag that `lean_obj_tag` reads
(`ObjectShape.Holds.caseTagBounded`); every shape but `live`. -/
def ObjectShape.caseBounded : ObjectShape → Bool
  | .live => false
  | _ => true

/-- A value of a shape other than `live` has a case tag that `lean_obj_tag` reads, in every
heap. -/
theorem ObjectShape.Holds.caseTagBounded {heap : CertiLean.Runtime.Heap} {shape : ObjectShape}
    {value : CertiLean.Runtime.Value} (holds : shape.Holds heap value)
    (bounded : shape.caseBounded = true) : value.ObjectCaseTagBounded := by
  cases holds with
  | liveTagged => simp [ObjectShape.caseBounded] at bounded
  | liveHeap address => exact .heap address
  | constructorTagged _ payload fits => exact .tagged payload fits
  | constructorHeap _ address => exact .heap address
  | tree _ _ _ holds =>
      cases holds with
      | tagged payload fits => exact .tagged payload fits
      | heap address => exact .heap address
  | fieldsTagged _ payload fits => exact .tagged payload fits
  | fieldsHeap _ address => exact .heap address
  | treeAt _ _ _ holds =>
      cases holds with
      | tagged _ payload fits => exact .tagged payload fits
      | heap _ address => exact .heap address
  | typed _ _ _ holds =>
      cases holds with
      | tagged _ payload fits => exact .tagged payload fits
      | heap _ address => exact .heap address

/-- `kindsShaped context kinded params`: `context` claims a shape other than `live` for every
parameter of `params` that `kinded` selects. -/
def kindsShaped (context : ShapeContext) (kinded : Param .impure → Bool)
    (params : List (Param .impure)) : Bool :=
  params.all fun param => !kinded param || (context param.fvarId).any ObjectShape.caseBounded

/-- **Kinded arguments from shapes.** Typed arguments with the parameter shapes of `context`,
which claims a shape other than `live` for every parameter that `kinded` selects
(`kindsShaped`), have case tags that `lean_obj_tag` reads at those parameters: the `kinds`
premise of a closure call over a callee that cases on parameters of any object kind. -/
theorem ParametersShaped.caseTagBounded {context : ShapeContext}
    {heap : CertiLean.Runtime.Heap} {kinded : Param .impure → Bool}
    {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
    (shaped : ParametersShaped context heap params arguments)
    (typed : ParametersTyped params arguments)
    (checked : kindsShaped context kinded params = true) :
    ∀ value ∈ keptArguments kinded params arguments, value.ObjectCaseTagBounded := by
  revert shaped checked
  induction typed with
  | nil => intro _ _ value member; simp [keptArguments] at member
  | @cons param params argument arguments _ _ rest =>
      intro shaped checked value member
      obtain ⟨head, tail⟩ := shaped
      simp only [kindsShaped, List.all_cons, Bool.and_eq_true] at checked
      simp only [keptArguments] at member
      by_cases selected : kinded param = true
      · rw [ite_eq_left selected] at member
        rcases List.mem_cons.mp member with rfl | member
        · have claimed := checked.1
          rw [selected, Bool.not_true, Bool.false_or] at claimed
          cases found : context param.fvarId with
          | none => simp [found] at claimed
          | some shape =>
              rw [found, Option.any_some] at claimed
              exact (head shape found).caseTagBounded claimed
        · exact rest tail checked.2 value member
      · rw [ite_eq_right selected] at member
        exact rest tail checked.2 value member

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A heap whose objects are all constructors has `OtherHeaders` in every memory and every
embedding. -/
theorem OtherHeaders.of_constructors {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext} {heap : CertiLean.Runtime.Heap}
    {memory : Memory.State}
    (constructors : ∀ address object, heap address = some object →
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes) :
    OtherHeaders embedding heap memory :=
  fun address object lookup other _ => absurd (constructors address object lookup) other

/-- Every object of the source state of a heap image is a constructor. -/
theorem HeapImage.source_constructors (image : HeapImage) :
    ∀ address object, image.source.heap address = some object →
      ∃ objectFields usizeFields scalarBytes,
        object.payload = .constructor objectFields usizeFields scalarBytes :=
  HeapImage.sourceFrom_heap (fun _ _ => ⟨_, _, _, rfl⟩) image _ fun _ _ lookup => by
    simp [CertiLean.Runtime.State.empty, CertiLean.Runtime.Heap.empty] at lookup

/-- **`OtherHeaders` at the image entry.** The source heap of every heap image has
`OtherHeaders` in every memory and every embedding: it holds only constructors. -/
theorem HeapImage.otherHeaders (image : HeapImage) {sourceNext : SourceAddress}
    {targetNext : Block} (embedding : BlockEmbedding sourceNext targetNext)
    (memory : Memory.State) : OtherHeaders embedding image.source.heap memory :=
  OtherHeaders.of_constructors image.source_constructors

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap (ShapeContext ParametersShaped kindsShaped)

/-- The further entry premise `OtherHeaders` of a world, a source state and a target memory. -/
abbrev otherHeadersAt : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop :=
  fun allocation state memory => OtherHeaders allocation.embedding state.heap memory

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {code : Name → Value}
  (checkedProgramInput : program.input = certified.program)
  {R : Source.CallRel (Runtime.model primitives)}
  (closed :
    ∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name arguments state finalState result)
  (refined : CountedCallsRefine program runtime projectionIds P functions 0 R)
  (entries : CountedCallsRefineEntries program runtime projectionIds P functions 0 R)
  (applications : CountedApplicationsRefine runtime projectionIds code primitives.applyClosure 0)
  (resultsObjects :
    ∀ {closureValue : Runtime.Value} {values : List Runtime.Value}
      {state finalState : Runtime.State} {result : Runtime.Value},
      primitives.applyClosure closureValue values state finalState result → result.IsObject)

include checkedProgramInput closed refined entries applications resultsObjects

/--
**The counted call of a generated function whose body has `cases` on parameters of any kind, from
shaped arguments and a caller with `OtherHeaders`.**

`ClosureCasesReadyOn.closureCountedCallRunToOn` at the further entry premises
`otherHeadersAt :: extra`, for every `extra` with the laws of that theorem, with its premises
`kinds` and `others` derived: the arguments have the parameter shapes of `shapes`
(`shaped`), which claims a shape other than `live` for every parameter that `kinded` selects
(`checked`, so `ParametersShaped.caseTagBounded` gives `kinds`), and the caller world meets
`OtherHeaders` as its first further premise (so `others` holds by membership). The laws of
`otherHeadersAt` are those of `OtherHeaders` (`OtherHeaders.keepsPreserveTarget` and the others);
the closure applications must keep it (`applicationsWith`).
The body may also have contract call `let`s of the map `contracts` of the contract primitives to
their C functions, when the typed calls of the primitives refine over `contracts` from the worlds
of `CountsReady 0`, the closure blocks, `otherHeadersAt` and `extra` (`contractsRefine`, which
holds by default at the empty map `contracts := fun _ => none`).
-/
theorem ClosureCasesReadyOn.closureCountedCallRunToShaped
    (above : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (callee : GeneratedCallee program runtime)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (applicationsWith :
      CountedApplicationsRefineWith runtime projectionIds code primitives.applyClosure 0
        (otherHeadersAt :: extra))
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (letAssigns : ∀ premise ∈ extra, KeepsLetAssign premise)
    (heaps :
      ∀ premise ∈ extra, ∀ ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory : Memory.State⦄,
        premise allocation source memory → later.heap = source.heap →
          premise allocation later memory)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {paps : List Name}
    (codePointers :
      ∀ {f : Name}, f ∈ paps → ∀ {info : Direct.FunctionInfo}
        (source :
          PartialApplicationSourceFunction callee.directContext LP64ClightContext.context f info)
        block, (clightModel program runtime).findSymbol source.identifier = some block →
          code f = .pointer block Offset.zero)
    (keep tagged shared kinded : Param .impure → Bool) {applies : Bool}
    {closures : Bool} {spines : List (FVarId × List Nat)}
    {contracts : Name → Option Clight.Function}
    (ready :
      ClosureCasesReadyOn certified program runtime projectionIds P primitives functions callee
        paps applies ((callee.declaration.params.toList.filter kinded).map Param.fvarId) false
        spines contracts
        ((callee.declaration.params.toList.filter keep).map Param.fvarId) []
        ((callee.declaration.params.toList.filter tagged).map Param.fvarId)
        ((callee.declaration.params.toList.filter shared).map Param.fvarId) callee.code)
    {shapes : ShapeContext}
    (checked : kindsShaped shapes kinded callee.declaration.params.toList = true)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (entry :
      CertiLean.Runtime.ArgumentsReady
        (keptArguments keep callee.declaration.params.toList arguments) state closures)
    (fits : CountsFit 0 state)
    (tags :
      ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ObjectTagDiscriminant state value)
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (spined : ParametersSpines spines state callee.declaration.params.toList arguments)
    (apart :
      applies = true → ∀ value ∈ keptArguments tagged callee.declaration.params.toList arguments,
        ∀ address, value = .heap address →
          ¬ CertiLean.Runtime.Reaches state
            (keptArguments keep callee.declaration.params.toList arguments) address)
    (sharedArguments :
      CertiLean.Runtime.SharedValues
        (keptArguments shared callee.declaration.params.toList arguments) state)
    (sharedClosures : closures = true → ∀ param, shared param = false)
    (nodup : (callee.declaration.params.toList.map fun param => param.fvarId.name).Nodup)
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) .empty entryState callee.code
        (.returned result bodyState))
    (contractsRefine :
      CallsRefineAt (WithCounts 0 (ClosureHeapAnd code (otherHeadersAt :: extra))) program runtime
        projectionIds P contracts primitives.call := by
      exact fun _ _ _ _ _ _ _ mapped => nomatch mapped) :
    CountedClightCallRunAboveTo above
      (fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory ∧
          ∀ premise ∈ otherHeadersAt :: extra, premise allocation sourceState memory)
      (fun _ _ _ => True) program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) 0 0
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ClosureCasesReadyOn.closureCountedCallRunToOn checkedProgramInput closed refined entries
    applications resultsObjects above callee applicationsWith
    (List.forall_mem_cons.mpr ⟨OtherHeaders.keepsPreserveTarget, preserves⟩)
    (List.forall_mem_cons.mpr ⟨OtherHeaders.keepsDecrement, decrements⟩)
    (List.forall_mem_cons.mpr ⟨OtherHeaders.keepsRelease, releases⟩)
    (List.forall_mem_cons.mpr ⟨OtherHeaders.keepsErase, erases⟩)
    (List.forall_mem_cons.mpr ⟨OtherHeaders.keepsFree, frees⟩)
    (List.forall_mem_cons.mpr ⟨OtherHeaders.keepsIncrementZero, increments⟩)
    (List.forall_mem_cons.mpr ⟨OtherHeaders.keepsLetAssign, letAssigns⟩)
    (List.forall_mem_cons.mpr
      ⟨fun _ _ later _ others same => show OtherHeaders _ later.heap _ from same ▸ others, heaps⟩)
    baseContext_eq codePointers keep tagged shared kinded ready
    (fun _ => ⟨otherHeadersAt, List.mem_cons_self .., fun _ _ _ others => others⟩)
    entry fits tags (shaped.caseTagBounded typed checked) spined apart sharedArguments
    sharedClosures nodup typed bound execution contractsRefine

end

end CertiLean.CompCert.V318.Concrete.Runtime
