/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Route.Unpacked
public import CertiLean.Simulation.Concrete.Heap.Counted.Join

/-!
# Filling a fresh constructor at a join point

When reuse fails, Lean can pass the new constructor to a join before storing its scalar
fields. Binding the single parameter changes its local name and preserves the heap.
The ordinary setter proof at that parameter then checks every uninitialized slot.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean CertiLean.EmitC CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.Runtime (InPlaceAtWith)

/-- The new object passes straight to a unary join. The body initializes every
full word before the continuation `tail`. -/
inductive JoinFill (decl : FunDecl .impure) (tail : Code .impure) : Code .impure → Prop where
  | mk {d : LetDecl .impure} {p : Param .impure} {info : CtorInfo} {args : Array (Arg .impure)}
      (param : decl.params.toList = [p])
      (shape : d.value = .ctor info args)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (chain : FillChain p.fvarId info tail (.initial info.ssize) decl.value) :
      JoinFill decl tail (.let d (.jmp decl.fvarId #[.fvar d.fvarId]))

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
  {fieldReads : Bool}
  {scalars : Bool}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}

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
    (found : sourceJoins decl.fvarId = some decl) (fill : JoinFill decl tail code)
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
  | mk param shape reference chain =>
    refine beginFillWith (codes := codes) environment ctor header shape reference place
      (by decide) ?_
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
    exact fillWith environment includes keeps setters little chain
      (child same (rest := lowering.lowering.clightJoins)) valid avoids below locals here
      ⟨fun i o lookup => counts i o (heap ▸ lookup), moved⟩ bodyTyped inPlace
      (ext.trans later) (preservation valid locals frame) run

end RouteStep

end CertiLean.CompCert.V318.Concrete.Runtime
