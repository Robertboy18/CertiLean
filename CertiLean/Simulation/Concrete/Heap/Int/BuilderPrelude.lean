/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Int.BuilderCall

/-! # Borrowed inputs and arithmetic temporaries before a member call -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

variable {drops : List FVarId} {room : Nat} {s : Runtime.State} {x : FVarId}
    {p : Primitives} {d : LetDecl .impure}

/-- A borrowed projection or static read binds a fresh local while leaving
the tokens in the caller's external frame untouched. -/
theorem Before.borrow (h : Before none drops room s) (v : Runtime.Value)
    (fresh : ∀ y ∈ drops, y.name ≠ x.name) :
    Before none drops room (s.write x v) := by
  obtain ⟨fits, big, frame, leaf⟩ := h
  exact ⟨fits, big.write (fun _ mem same => False.elim (fresh _ mem same)), frame,
    moveLocals leaf rfl rfl⟩

/-- Any borrowed object projection can precede the member. The projection
itself carries no separate ownership obligation. -/
theorem Before.projection {i : Nat} {y : FVarId}
    (shape : d.value = .oproj i y) (fresh : ∀ z ∈ drops, z.name ≠ d.fvarId.name) :
    CountedLetStep p (some (Before none drops room)) (some (Before none drops room)) d := by
  intro s t v h evaluation
  rw [shape] at evaluation
  obtain ⟨_, _, projected⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
  cases projected
  exact Before.borrow h v fresh

/-- A read of a loaded static is borrowed, even if the value is a reference. -/
theorem Before.static {f : Name} {P : List (Decl .impure)} {reads : List Name}
    (calls : Calls p P reads) (outside : f ∉ P.map (·.name)) (read : f ∉ Source.primNames)
    (shape : d.value = .fap f #[]) (fresh : ∀ z ∈ drops, z.name ≠ d.fvarId.name) :
    CountedLetStep p (some (Before none drops room)) (some (Before none drops room)) d := by
  intro s t v h evaluation
  rw [shape] at evaluation
  obtain ⟨_, _, step⟩ := Source.evalLet_fap_inv evaluation
  have same : t = s := (calls outside step).1 read
  subst t
  exact Before.borrow h v fresh

/-- Arithmetic computes an owned temporary using one unit of count room.
The result may alias an existing reference if a primitive retained its input. -/
theorem Before.arith {op : Source.Model.IntOp} {P : List (Decl .impure)}
    {reads : List Name} {args : Array (Arg .impure)}
    (calls : Calls p P reads) (outside : op.name ∉ P.map (·.name)) (unread : op.name ∉ reads)
    (shape : d.value = .fap op.name args) (limit : 1 + room < 2 ^ 31) :
    CountedLetStep p (some (Before none drops (room + 1)))
      (some (Before (some d.fvarId) drops room)) d := by
  intro s t v h evaluation
  rw [shape] at evaluation
  obtain ⟨_, _, call⟩ := Source.evalLet_fap_inv evaluation
  have step := (calls outside call).2 unread
  obtain ⟨fits, big, frame, leaf⟩ := h
  have pending : Pending [] frame (room + 1) s :=
    ⟨leaf, fits, by simp [State.DropsBig], by simp⟩
  have owned := pending.arith (x := d.fvarId) limit (by simp) step
  have read : (t.write d.fvarId v).read d.fvarId = some v := by
    rw [State.read_write, ite_eq_left rfl]
  refine ⟨owned.fits, ?_, v, frame, read, ?_⟩
  · have old := (step.keepsBigBelow.dropsBig ⟨leaf.1.below, big⟩).2
    change (t.write d.fvarId v).DropsBig (d.fvarId :: drops)
    intro id mem addr found
    rcases List.mem_cons.mp mem with rfl | prev
    · exact owned.big List.mem_cons_self found
    · exact (old.write (fun _ _ _ _ eq => step.bigAt leaf.1.below eq)) prev found
  · have kept := owned.leaf
    rw [List.filterMap_cons_some read] at kept
    exact kept

end CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}

    {returnType : Expr} {next : Code .impure}
    {here after : Option (Runtime.State → Prop)}

/-- Lift a projection transport to the framed caller. The next invariant
may change independently of the extra heap premise and the root type. -/
theorem BodyModule.countedProjectionStep
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {module : BodyModule program functions} {witness : BodyWitness}
    {declaration : LetDecl .impure} {objectId : FVarId} {index : Nat}
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (valueShape : declaration.value = .oproj index objectId)
    (checked : module.checkAtWith profile P callee true true (.value witness)
      (.let declaration next) = true)
    (keeps : TieKeeps projectionIds extra)
    (site : CountedLetStep primitives here after declaration)
    (suffix : module.checkAtWith profile P callee true true witness next = true →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) after
        program runtime primitives projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next [] none [WithCounts 0 extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) here
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) [] none [WithCounts 0 extra] := by
  simp only [BodyModule.checkAtWith, BodyModule.checkBody, BodyProfile.checkValueNode, BodyProfile.checkValue,
    BodyProfile.checkScalarConstructor, valueShape, Bool.or_false,
    Bool.and_eq_true, Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
    objectType⟩, nextChecked⟩ := checked
  subst projectionIds_eq
  exact LocatedRecursiveWith.intro_entryPremise
    fun premises located tied typed holds rootExtension preserved execution =>
      LocatedEntryRelation.projectionLetSimulation
        (primitives := primitives) certificate composites_eq
        callee.functionNames compatibility valueShape objectType located typed execution
        fun outcome _ _ evaluation preservation childLocated childTyped nextExecution =>
          (suffix nextChecked).elim_entryPremise premises childLocated
            (keeps.writeCounts
              (keeps.preserveCounts tied located.entry.invariant.state.runtime
                outcome.allocationExtension preservation)
              childLocated.entry.invariant.state outcome.destinationLookup
              outcome.assignment)
            childTyped (site holds evaluation)
            (rootExtension.trans outcome.allocationExtension)
            ((preserved.existing premises preservation).assignLocation
              (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
              outcome.assignment)
            nextExecution

end CertiLean.CompCert.V318.Concrete.Runtime
