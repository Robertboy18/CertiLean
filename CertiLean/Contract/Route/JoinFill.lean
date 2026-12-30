/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Route.Unpacked
public import CertiLean.Simulation.Concrete.Heap.Counted.Join

/-!
# Filling a fresh constructor at a join point

When reuse fails, Lean can initialize the unchanged fields in the allocation arm
and the changed fields at a shared join. The jump renames the pending object and
preserves the heap. A single mask tracks the fields initialized on either side.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean CertiLean.EmitC CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.Runtime (InPlaceAtWith)

/-- Stores on a single pending constructor. The last mask `after` records the
writes so far, with no requirement that they already cover the entire payload. -/
inductive FillPrefix (x : FVarId) (info : CtorInfo) (after : ScalarMask) (tail : Code .impure) :
    ScalarMask → Code .impure → Prop where
  | done : FillPrefix x info after tail after tail
  | scalar {m next w k y ty} (fit : 8 * w + k < UInt32.size)
      (aligned : Int.ofNat (8 + 8 * w + k) % ScalarSetRuntimeLayer.storeAlignment ty = 0)
      (rest : FillPrefix x info after tail (ScalarMask.scalar k ty info m) next) :
      FillPrefix x info after tail m (.sset x w k y ty next)
  | usize {m next i y} (fit : i < UInt32.size)
      (rest : FillPrefix x info after tail (ScalarMask.usize i info m) next) :
      FillPrefix x info after tail m (.uset x i y next)

/-- After zero or more stores the fresh object passes to a unary join. The body
may unpack scalar fields while filling every full word before the continuation `tail`. -/
inductive JoinFill (decl : FunDecl .impure) (tail : Code .impure)
    (loads boxes : Bool) : Code .impure → Prop where
  | mk {d : LetDecl .impure} {p : Param .impure} {info : CtorInfo} {args : Array (Arg .impure)}
      (param : decl.params.toList = [p])
      (shape : d.value = .ctor info args)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      {code : Code .impure} {m : ScalarMask}
      (stores : FillPrefix d.fvarId info m (.jmp decl.fvarId #[.fvar d.fvarId])
        (.initial info.ssize) code)
      (chain : FillPath loads p.fvarId info tail m decl.value boxes) :
      JoinFill decl tail loads boxes (.let d code)

/-- A sole parameter reads the value of the sole variable argument. -/
private theorem readBinding {primitives : CertiLean.Runtime.Primitives} {x : FVarId}
    {p : Param .impure} {s t : CertiLean.Runtime.State} {vs : List CertiLean.Runtime.Value}
    (args : EvalArgs (CertiLean.Runtime.model primitives) s [.fvar x] vs)
    (bound : bindParams (CertiLean.Runtime.model primitives) [p] vs s = some t) :
    t.read p.fvarId = s.read x := by
  match vs with
  | [] | _ :: _ :: _ => simp [bindParams] at bound
  | [_] =>
    simp only [bindParams] at bound
    cases bound
    exact (CertiLean.Runtime.State.read_write _ _ _ _).trans
      (by rw [ite_eq_left rfl]; exact (EvalArg.fvar_read args.head).symm)

/-- Renaming the local keeps the pending constructor's initialized fields, as
well as the full scalar relation for every other object. -/
private theorem Filling.rename {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {x y : FVarId} {info : CtorInfo} {m : ScalarMask} {reserved : Block → Prop}
    {a b : BlockAllocation} {s t : CertiLean.Runtime.State} {mem out : Memory.State}
    (held : Filling ids codes good x info m a s mem)
    (rel : AllocationStateRelation ids reserved a s mem)
    (read : t.read y = s.read x) (heap : t.heap = s.heap) (ext : a.Extends b)
    (frontier : mem.nextBlock.toNat ≤ out.nextBlock.toNat)
    (agrees : ∀ i o, s.heap i = some o → mem.AgreesAt out (a.embedding i)) :
    Filling ids codes good y info m b t out := by
  obtain ⟨_, _, _, start, partialHeap, rest⟩ := held
  refine ⟨_, _, _, start, ?_, fun p laws h =>
    laws.jump rel heap ext frontier agrees (rest p laws h)⟩
  intro ready
  obtain ⟨i, o, fs, ws, bs, localRead, found, payload, nf, nw, nb, reads, others⟩ :=
    partialHeap ready
  refine ⟨i, o, fs, ws, bs, read.trans localRead, heap ▸ found, payload, nf, nw, nb, ?_, ?_⟩
  · rw [ext.toBlock_eq (rel.heapAddressBelow found)]
    exact reads.agrees (agrees _ _ found)
  intro j u fields words bytes ne lookup kind
  rw [heap] at lookup
  rw [ext.toBlock_eq (rel.heapAddressBelow lookup)]
  exact (others j u fields words bytes ne lookup kind).ofAgreesAt (agrees _ _ lookup)

namespace RouteStep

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
  {fieldReads : CertiLean.Runtime.DeleteReads}
  {scalars : Bool}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

set_option quotPrecheck false in
/-- Simulation with the pending object's initialized slots given by the mask. -/
local notation "Pending " x:arg info:arg mask:arg code:arg =>
  LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
    (some fun s => InPlaceAtWith fieldReads sourceJoins s code) program runtime primitives
    projectionIds directContext lowered functionContinuation executionContinuation targetLocals
    rootAllocation sourceJoins sourceResult resultRelation code clightTail root
    [WithCounts 0 (Filling projectionIds codes good x info mask)]

/-- Carry the pending readback through a prefix of stores without closing the mask. -/
theorem fillPrefixWith {x : FVarId} {info : CtorInfo} {m after : ScalarMask}
    {code tail : Code .impure}
    (environment : ErasedLetProgramEnvironment certified program runtime functionDeclaration
      directContext lowered.function)
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader)
    (little : primitives.byteOrder = .little)
    (stores : FillPrefix x info after tail m code)
    (child : Pending x info after tail) : Pending x info m code := by
  induction stores with
  | done => exact child
  | scalar fit aligned _ ih =>
    exact scalarSetToWith environment includes setters little fit aligned Filling.setter ih
  | usize fit _ ih => exact usizeSetToWith environment includes setters fit Filling.setter ih

/-- The simulation crosses the jump with a partial readback of the new object.
It resumes with the ordinary heap relation once the join has filled every word. -/
theorem joinFillWith {decl : FunDecl .impure} {code tail : Code .impure}
    (environment : ErasedLetProgramEnvironment certified program runtime functionDeclaration
      directContext lowered.function)
    (structural : JumpStructuralEnvironment program runtime projectionIds directContext lowered
      functionContinuation root)
    (box : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (ctor : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (header : Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (includes : ScalarSetRuntimeLayer.Includes runtime program)
    (setters : ScalarSetters program runtimeHeader)
    (little : primitives.byteOrder = .little)
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    (place : primitives.KeepsInPlace)
    {loads boxes : Bool}
    (support : loads = true → FillSupport program runtime projectionIds runtimeHeader primitives)
    (helpers : BoxSupport program runtime scalars boxes)
    (scalarHeap : boxes = true → scalars = true →
      ∀ ⦃a s mem⦄, good a s mem → ScalarHeapReady a s mem)
    (found : sourceJoins decl.fvarId = some decl) (fill : JoinFill decl tail loads boxes code)
    (child : ∀ ⦃k : ClightSemantics.Continuation (clightModel program runtime)⦄,
      k.callContinuation = executionContinuation.callContinuation →
      ∀ ⦃rest : List Clight.Statement⦄,
        LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
          (some fun s => InPlaceAtWith fieldReads sourceJoins s tail) program runtime primitives
          projectionIds directContext lowered functionContinuation k targetLocals rootAllocation
          sourceJoins sourceResult resultRelation tail rest root [WithCounts 0 good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some fun s => InPlaceAtWith fieldReads sourceJoins s code) program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      [WithCounts 0 good] := by
  cases fill with
  | mk param shape reference stores chain =>
    refine beginFillWith (codes := codes) environment ctor header shape reference place
      (by decide) (fillPrefixWith environment includes setters little stores ?_)
    intro valid avoids below locals _ _ a mem s located both typed guarded ext frame execution
    refine structural.jumpStep environment box located typed execution
      fun {_} {_} {_} target args bound {_} same {_} {_} {_} {_} lowering {_} {_} {_}
        here bodyTyped later preservation run => ?_
    obtain rfl := Option.some.inj (target.symm.trans found)
    have rel := located.entry.invariant.state.runtime
    have preserved := preservation
      (reserved := fun b => ∃ i o, s.heap i = some o ∧ a.embedding i = b)
      (earlier := mem)
      (fun _ ⟨_, _, lookup, eq⟩ => eq ▸ rel.heapBlockValid lookup)
      (fun {id _ ty} localBlock ⟨_, _, lookup, eq⟩ => by
        subst eq
        exact rel.heapBlock_not_reserved lookup ⟨id, ty, localBlock⟩)
      (Memory.State.PreservesReservedBlocks.refl _ mem)
    have heap := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
    have agrees := fun i o lookup => preserved.agrees _ ⟨i, o, lookup, rfl⟩
    have counts := both.1.of_agreesAt rel later agrees
    have inPlace := InPlaceAtWith.jump guarded found args bound
    rw [param] at bound
    have moved := both.2.rename rel (readBinding args bound) heap later
      preserved.frontierMonotone agrees
    exact fillPathWith environment place support includes keeps setters little helpers scalarHeap chain
      (child same (rest := lowering.lowering.clightJoins)) valid avoids below locals here
      ⟨fun i o lookup => counts i o (heap ▸ lookup), moved⟩ bodyTyped inPlace
      (ext.trans later) (preservation valid locals frame) run

end RouteStep

end CertiLean.CompCert.V318.Concrete.Runtime
