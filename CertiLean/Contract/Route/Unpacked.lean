/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.BoxRelease
public import CertiLean.Simulation.Concrete.Heap.Decrement.Call
public import CertiLean.Simulation.Concrete.Jump.Data

/-!
# Unpacking scalar fields while a constructor is being filled

Lean can emit a constructor allocation before it unboxes the values for its scalar fields.
The object is absent from the full scalar relation until its setters finish. The local writes
of an unbox preserve every field already set. A successful unpack of a `UInt8`, `UInt16` or `UInt32`
also proves that its operand is a tagged word, so dropping the box cannot release a heap object.
For heap-backed scalars the box must be disjoint from the pending object by layout. Its
decrement has no child objects to release (`SeparateBox.live`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Runtime (InPlaceAtWith)

namespace Filling

variable {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {x : FVarId} {info : CtorInfo} {mask : ScalarMask}

/-- A target frame that preserves existing blocks preserves the pending constructor
and every other part of the caller's invariant. -/
theorem preserve : KeepsPreserveTarget (Filling ids codes good x info mask) := by
  intro _ _ _ _ _ _ _ rel ext frame held
  obtain ⟨_, _, _, start, pending, rest⟩ := held
  exact ⟨_, _, _, start, fun ready => (pending ready).transport
      (fun _ _ found => rel.heapAddressBelow found) (fun _ _ found => rel.heapBlockValid found)
      ext frame,
    fun p laws h => laws.preserveTarget rel ext frame (rest p laws h)⟩

/-- The call preserves existing blocks and writes only its result local. The local differs
from the one holding the constructor, and the heap avoids all the caller's local blocks. -/
theorem assign {program runtime locals allocation state memory value}
    {ctx : Direct.Context} {lowering : ToClight.State} {d : LetDecl .impure}
    {destination : LetLocal ctx LP64ClightContext.context lowering d}
    (held : Filling ids codes good x info mask allocation state memory)
    (different : x.name ≠ d.fvarId.name)
    (call : LetCallOutcome program runtime ids locals allocation state state memory destination value)
    (frame : memory.PreservesExistingBlocks call.callMemory) :
    Filling ids codes good x info mask call.laterAllocation (state.write d.fvarId value)
      call.finalMemory := by
  obtain ⟨_, _, _, start, pending, rest⟩ := held
  have rel := call.initialRelation.runtime
  have ext := call.allocationExtension
  refine ⟨_, _, _, start, ?_, fun p laws h => laws.letAssign rel call.finalRelation.runtime
    rfl ext frame call.destinationLookup call.assignment (rest p laws h)⟩
  intro ready
  obtain ⟨addr, obj, fs, ws, bs, read, found, kind, nf, nw, nb, reads, others⟩ :=
    (pending ready).transport (fun _ _ h => rel.heapAddressBelow h)
      (fun _ _ h => rel.heapBlockValid h) ext frame
  have agrees : ∀ a o, state.heap a = some o →
      call.callMemory.AgreesAt call.finalMemory (call.laterAllocation.embedding a) := by
    intro a o h
    apply Memory.assignLocation_agreesAt_of_ne _ call.assignment
    intro eq
    apply rel.heapBlock_not_reserved h
    rw [← ext.toBlock_eq (rel.heapAddressBelow h), eq]
    exact ⟨_, _, call.destinationLookup⟩
  refine ⟨addr, obj, fs, ws, bs, ?_, found, kind, nf, nw, nb, reads.agrees (agrees _ _ found),
    fun a o fields words bytes ne h payload =>
      (others a o fields words bytes ne h payload).ofAgreesAt (agrees a o h)⟩
  rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ different]

end Filling

/-- The runtime facts required to interleave small scalar unboxes with setter calls. -/
structure FillSupport (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (header : Program.HeaderBoundary)
    (primitives : CertiLean.Runtime.Primitives) : Prop where
  projection : ids = Program.GeneratedMainInlineHeader.identifiers.projection
  emitted : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program
  boxing : CertiLean.Runtime.BoxingRefinement primitives
  counts : RefCountRuntimeLayer.Includes runtime
  decHeader : Nonempty
    (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context header)
  decrement : CertiLean.Runtime.DecrementRefinement primitives

/-- Changing call dispatch preserves all the primitives used to fill scalar fields. -/
theorem FillSupport.change {program runtime ids header} {primitives other : CertiLean.Runtime.Primitives}
    (h : FillSupport program runtime ids header primitives)
    (same : other = { primitives with call := other.call, applyClosure := other.applyClosure }) :
    FillSupport program runtime ids header other := by
  rw [same]
  exact ⟨h.projection, h.emitted, ⟨h.boxing.box, h.boxing.unbox⟩, h.counts, h.decHeader,
    ⟨h.decrement.decrement, h.decrement.delete⟩⟩

/-- Heap boxes need the scalar heap relation and the external helpers. -/
def objectUnboxType (type : Expr) : Bool :=
  boxingScalarType? type && !taggedBoxType? type

/-- Accept either a tagged scalar, or a heap box disjoint by layout. -/
def unpackType (boxes : Bool) (info : CtorInfo) (type : Expr) : Bool :=
  ScalarUnbox.check type || (boxes && outsideBox info && objectUnboxType type)

/-- Additional evidence required only when the path can read a heap box. -/
def BoxSupport (program : CheckedProgram) (runtime : Runtime.Interface)
    (scalars boxes : Bool) : Prop :=
  boxes = true → scalars = true ∧ UnboxMembers program ∧
    ∃ ghost, ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost

/-- The exact slots made readable by a constructor prefix. With `loads` enabled
the compiler may unpack a scalar and immediately drop its box. Both
forms of decrement preserve the pending object. Heap boxes additionally
require the switch `boxes`. -/
inductive FillSteps (loads boxes : Bool) (x : FVarId) (info : CtorInfo) (tail : Code .impure) :
    ScalarMask → Code .impure → Prop where
  | done {m : ScalarMask} (all : m.covers info.usize info.ssize = true) :
      FillSteps loads boxes x info tail m tail
  | scalar {m next w k y ty}
      (fit : 8 * w + k < UInt32.size)
      (aligned : Int.ofNat (8 + 8 * w + k) % ScalarSetRuntimeLayer.storeAlignment ty = 0)
      (rest : FillSteps loads boxes x info tail (ScalarMask.scalar k ty info m) next) :
      FillSteps loads boxes x info tail m (.sset x w k y ty next)
  | usize {m next i y} (fit : i < UInt32.size)
      (rest : FillSteps loads boxes x info tail (ScalarMask.usize i info m) next) :
      FillSteps loads boxes x info tail m (.uset x i y next)
  | unbox {m next k y} {d : LetDecl .impure}
      (allowed : loads = true) (shape : d.value = .unbox y)
      (typed : unpackType boxes info d.type = true)
      (fresh : x.name ≠ d.fvarId.name) (source : y.name ≠ d.fvarId.name)
      (drop : k = next ∨ ∃ check, k = .dec y 1 check false none next)
      (rest : FillSteps loads boxes x info tail m next) :
      FillSteps loads boxes x info tail m (.let d k)

/-- A checked initialization path. By default only tagged unboxes are allowed. -/
abbrev FillPath (loads : Bool) (x : FVarId) (info : CtorInfo) (tail : Code .impure)
    (m : ScalarMask) (code : Code .impure) (boxes : Bool := false) : Prop :=
  FillSteps loads boxes x info tail m code

/-- With unboxes disabled, this is the consecutive setter rule. -/
theorem FillPath.consecutive {x info tail m code boxes}
    (path : FillPath false x info tail m code boxes) :
    FillChain x info tail m code := by
  induction path with
  | done all => exact .done all
  | scalar fit aligned _ ih => exact .scalar fit aligned ih
  | usize fit _ ih => exact .usize fit ih
  | unbox allowed => contradiction

/-- Small integer unboxes can only have a tagged operand. -/
theorem ScalarUnbox.taggedInput {order ty input before after value}
    (typed : ScalarUnbox.check ty = true)
    (step : CertiLean.Runtime.UnboxEvaluation order ty input before after value) :
    ∃ payload, input = .tagged payload := by
  cases step <;> first | exact ⟨_, rfl⟩ | exact (Bool.false_ne_true typed).elim

namespace RouteStep
variable {fieldReads : CertiLean.Runtime.DeleteReads}


variable
  {moduleName : Name}
  {declarationNames : Array Name}
  {output : String}
  {resolved : Resolve.FunctionSection}
  {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary}
  {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram}
  {runtime : Runtime.Interface}
  {primitives : CertiLean.Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {functionDeclaration : Decl .impure}
  {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation}
  {reserved : Block → Prop}
  {rootMemory : Memory.State}
  {returnType : Expr}
  {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
  {resultRelation :
    ExecResult (CertiLean.Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
  {clightTail : List Clight.Statement}
  {root : Option LexicalRoot}
  {headroom : Nat}
  {scalars : Bool}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {next : Code .impure}
variable {x y : FVarId} {info : CtorInfo} {m : ScalarMask}
  (environment : ErasedLetProgramEnvironment certified program runtime functionDeclaration
    directContext lowered.function)
  (support : FillSupport program runtime projectionIds runtimeHeader primitives)
  (place : primitives.KeepsInPlace)

include environment support

/-- At a tagged operand there is no heap decrement. The partial readback need only
survive the target frame. -/
private theorem taggedDecWith {check : Bool}
    (child : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => InPlaceAtWith fieldReads sourceJoins s next) program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation next clightTail root
      [WithCounts headroom good])
    (preserve : KeepsPreserveTarget good) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => InPlaceAtWith fieldReads sourceJoins s (.dec y 1 check false none next) ∧
        ∃ payload, s.read y = some (.tagged payload)) program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.dec y 1 check false none next)
      clightTail root [WithCounts headroom good] := by
  obtain ⟨header⟩ := support.decHeader
  refine LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedDecCallGuarded (closures := false) (bigs := false)
      (scalars := false) (containers := false)
      (fact := InvariantHolds (some fun s =>
        InPlaceAtWith fieldReads sourceJoins s (.dec y 1 check false none next) ∧
        ∃ payload, s.read y = some (.tagged payload)))
      (nextFact := InvariantHolds (some fun s => InPlaceAtWith fieldReads sourceJoins s next))
      ?_ support.counts support.decrement environment.checkedProgramInput header
      environment.functionNames
      (fun held _ step => InPlaceAtWith.decrement (primitives := Source.Model.prims)
        held.1 Source.Model.prims_keepsInPlace step)
      ?_ preserve (by nofun) (LocatedRecursiveWith.counted_of_withCounts child))
  · intro _ _ _ held _ _ _ read
    obtain ⟨_, tagged⟩ := held.2
    rw [tagged] at read
    cases read
  · intro _ _ held read
    obtain ⟨_, tagged⟩ := held.2
    rw [tagged] at read
    cases read

set_option quotPrecheck false in
/-- The simulation at a partially initialized object. -/
local notation "Pending " mask:arg code:arg =>
  LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
    (some fun s => InPlaceAtWith fieldReads sourceJoins s code) program runtime primitives
    projectionIds directContext lowered functionContinuation executionContinuation targetLocals
    rootAllocation sourceJoins sourceResult resultRelation code clightTail root
    [WithCounts headroom (Filling projectionIds codes good x info mask)]

/-- A decrement of a known, childless box. The generic release rule carries
the readback while `x` is live. The source transition proves it remains live. -/
private theorem boxDecWith {check : Bool} (child : Pending m next) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => InPlaceAtWith fieldReads sourceJoins s (.dec y 1 check false none next) ∧
        SeparateBox x y s) program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.dec y 1 check false none next)
      clightTail root [WithCounts headroom (Filling projectionIds codes good x info m)] := by
  obtain ⟨header⟩ := support.decHeader
  have inner := LocatedRecursiveWith.counted_of_withCounts (otherType := default) child
  refine LocatedRecursiveWith.withCounts_of_counted (otherType := default) ?_
  intro valid avoids below locals lower temps a mem s located counts guard held
  refine LocatedEntryRelation.countedDecCallGuarded (closures := false) (bigs := false)
    (scalars := false) (containers := false)
    (extra := WhileLive x (Filling projectionIds codes good x info m))
    (fact := InvariantHolds (some fun s =>
      InPlaceAtWith fieldReads sourceJoins s (.dec y 1 check false none next) ∧ SeparateBox x y s))
    (nextFact := fun s => InPlaceAtWith fieldReads sourceJoins s next ∧ LiveLocal x s)
    (fun h _ => h.2.frees) support.counts support.decrement environment.checkedProgramInput
    header environment.functionNames
    (fun h read step => ⟨InPlaceAtWith.decrement (primitives := Source.Model.prims)
      h.1 Source.Model.prims_keepsInPlace step, h.2.live read step⟩)
    (fun _ _ => ⟨WhileLive.decrement, WhileLive.release⟩)
    (WhileLive.preserve Filling.preserve) (by nofun) ?_ (by nofun)
    valid avoids below locals located counts guard (fun _ => held)
  intro valid' avoids' below' locals' _ _ _ _ _ located' counts' guarded kept
  exact inner valid' avoids' below' locals' located' counts' guarded.1 (kept guarded.2)

include place

/-- An unbox transfers the pending readback unchanged and proves that dropping its
operand, if requested, follows the tagged branch. -/
private theorem unpackWith {d : LetDecl .impure} {k : Code .impure}
    (shape : d.value = .unbox y) (typed : ScalarUnbox.check d.type = true)
    (fresh : x.name ≠ d.fvarId.name) (source : y.name ≠ d.fvarId.name)
    (drop : k = next ∨ ∃ check, k = .dec y 1 check false none next)
    (child : Pending m next) : Pending m (.let d k) := by
  have later : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => InPlaceAtWith fieldReads sourceJoins s k ∧
        ∃ payload, s.read y = some (.tagged payload)) program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation k clightTail root
      [WithCounts headroom (Filling projectionIds codes good x info m)] := by
    rcases drop with rfl | ⟨check, rfl⟩
    · exact child.mono_holds (fun _ h => h.1)
    · exact taggedDecWith environment support child Filling.preserve
  have ids := support.projection
  subst projectionIds
  obtain ⟨_, _, ⟨scalar⟩⟩ := ScalarUnbox.nonempty_of_check typed
  intro valid avoids below locals lower temps allocation mem state located both st inPlace ext rootFrame run
  have frame : RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
      rootAllocation := ⟨valid, avoids, below, locals⟩
  refine LocatedEntryRelation.unboxLetSimulation support.emitted environment.functionNames
    support.boxing scalar shape rfl located st run ?_
  intro value _ _ _ outcome eval preserve childLocated childTyped rest
  have guarded := InPlaceAtWith.letStep inPlace place eval
  rw [shape] at eval
  obtain ⟨input, read, ev⟩ := (EvalLet.unbox_iff ..).mp eval
  obtain ⟨payload, rfl⟩ := ScalarUnbox.taggedInput typed (support.boxing.unbox _ _ _ _ _ ev)
  exact later valid avoids below locals childLocated
    ⟨CountsReady.keepsLetAssign headroom outcome.initialRelation.runtime
      outcome.finalRelation.runtime rfl outcome.allocationExtension preserve
      outcome.destinationLookup outcome.assignment both.1,
     both.2.assign fresh outcome preserve⟩ childTyped
    ⟨guarded, payload, by rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ source]; exact read⟩
    (ext.trans outcome.allocationExtension)
    ((RootFrame.Preserves.existing frame rootFrame preserve).assignLocation frame
      outcome.destinationLookup outcome.assignment) rest

omit environment support place in
/-- With the scalar heap switch on, every earlier readback in `Filling`
supplies the partial scalar relation at the current point. -/
private theorem Filling.pending
    (scalarHeap : ∀ ⦃a s mem⦄, good a s mem → ScalarHeapReady a s mem)
    {a s mem} (held : Filling projectionIds codes good x info m a s mem) :
    ScalarsBut x info m a s mem := by
  obtain ⟨_, _, _, start, pending, _⟩ := held
  exact pending (scalarHeap start)

/-- A heap unbox reads only a box disjoint from the pending layout. The
source unbox still identifies the box after assignment to the fresh local. -/
private theorem unpackBoxWith {d : LetDecl .impure} {k : Code .impure}
    (members : UnboxMembers program) {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost)
    (little : primitives.byteOrder = .little)
    (scalarHeap : ∀ ⦃a s mem⦄, good a s mem → ScalarHeapReady a s mem)
    (large : outsideBox info = true) (shape : d.value = .unbox y)
    (typed : objectUnboxType d.type = true)
    (fresh : x.name ≠ d.fvarId.name) (source : y.name ≠ d.fvarId.name)
    (drop : k = next ∨ ∃ check, k = .dec y 1 check false none next)
    (child : Pending m next) : Pending m (.let d k) := by
  have later : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => InPlaceAtWith fieldReads sourceJoins s k ∧ SeparateBox x y s)
      program runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      k clightTail root [WithCounts headroom (Filling projectionIds codes good x info m)] := by
    rcases drop with rfl | ⟨check, rfl⟩
    · exact child.mono_holds (fun _ h => h.1)
    · exact boxDecWith environment support child
  have ids := support.projection
  subst projectionIds
  simp only [objectUnboxType, Bool.and_eq_true, Bool.not_eq_true'] at typed
  obtain ⟨ty, eq⟩ := Correspondence.ScalarBoxingType.of_boxingScalarType typed.1
  have object : taggedBoxType? ty.expr = false := by rw [eq]; exact typed.2
  intro valid avoids below locals lower temps allocation mem state located both st inPlace ext frame run
  have rootValid : RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
      rootAllocation := ⟨valid, avoids, below, locals⟩
  refine LocatedEntryRelation.objectUnboxLetSimulation support.emitted members includes
    environment.functionNames support.boxing little object shape eq.symm located
    ((Filling.pending scalarHeap both.2).boxReads large) st run ?_
  intro value _ _ _ outcome eval preserve childLocated childTyped rest
  have guarded := InPlaceAtWith.letStep inPlace place eval
  rw [shape] at eval
  obtain ⟨input, read, ev⟩ := (EvalLet.unbox_iff ..).mp eval
  have unbox := support.boxing.unbox _ _ _ _ _ ev
  rw [little, ← eq] at unbox
  obtain ⟨j, rfl⟩ := UnboxEvaluation.exists_heap object unbox
  obtain ⟨o, ws, bs, found, payload, size⟩ := UnboxEvaluation.small unbox
  have after := both.2.assign fresh outcome preserve
  have separate : SeparateBox x y (state.write d.fvarId value) :=
    (Filling.pending scalarHeap after).separate large
      ((CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ source).trans read)
      found payload size
  exact later valid avoids below locals childLocated
    ⟨CountsReady.keepsLetAssign headroom outcome.initialRelation.runtime
      outcome.finalRelation.runtime rfl outcome.allocationExtension preserve
      outcome.destinationLookup outcome.assignment both.1, after⟩ childTyped
    ⟨guarded, separate⟩ (ext.trans outcome.allocationExtension)
    ((RootFrame.Preserves.existing rootValid frame preserve).assignLocation rootValid
      outcome.destinationLookup outcome.assignment) rest

omit support in
/-- Run every setter and any intervening unboxes. Return to the caller's ordinary invariant
only once every scalar slot is known to be readable. Paths that do not read
heap boxes require neither unbox helpers nor a scalar heap invariant. -/
theorem fillPathWith {code : Code .impure} {loads boxes : Bool}
    (available : loads = true → FillSupport program runtime projectionIds runtimeHeader primitives)
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    (setters : ScalarSetters program runtimeHeader) (little : primitives.byteOrder = .little)
    (helpers : BoxSupport program runtime scalars boxes)
    (scalarHeap : boxes = true → scalars = true →
      ∀ ⦃a s mem⦄, good a s mem → ScalarHeapReady a s mem)
    (path : FillPath loads x info next m code boxes)
    (child : LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => InPlaceAtWith fieldReads sourceJoins s next) program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation next clightTail root
      [WithCounts headroom good]) :
    Pending m code := by
  induction path with
  | done all =>
    intro valid avoids below locals _ _ _ _ _ located both
    exact child valid avoids below locals located ⟨both.1, both.2.close keeps all⟩
  | scalar fit aligned _ ih =>
    exact scalarSetToWith environment includes setters little fit aligned Filling.setter ih
  | usize fit _ ih => exact usizeSetToWith environment includes setters fit Filling.setter ih
  | unbox allowed shape typed fresh source drop _ ih =>
    have support := available allowed
    simp only [unpackType, Bool.or_eq_true, Bool.and_eq_true] at typed
    rcases typed with tagged | ⟨⟨enabled, large⟩, object⟩
    · exact unpackWith environment support place shape tagged fresh source drop ih
    obtain ⟨on, members, _, unboxes⟩ := helpers enabled
    exact unpackBoxWith environment support place members unboxes little (scalarHeap enabled on)
      large shape object fresh source drop ih

end RouteStep

end CertiLean.CompCert.V318.Concrete.Runtime
