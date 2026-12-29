/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Closing.Line
public import CertiLean.EndToEnd.Body.Profile
public import CertiLean.Simulation.Concrete.Heap.Counted.LetSteps
public import CertiLean.Simulation.Concrete.Closure.ApplicationLet
public import CertiLean.Simulation.Concrete.Closure.Return
public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Contract.Counted.Run
public import CertiLean.Simulation.Concrete.Body.Counted.Shaped
public import CertiLean.Simulation.Contract.Route
public import CertiLean.Simulation.Concrete.StraightLine.Check
import all Lean.Compiler.LCNF.Basic

/-! # Constructor stores in a checked generated function

Preserve the scalar heap relation across the allocation, the scalar store
and return. The ordinary object relation alone gives no scalar loads.
-/

@[expose] public section
namespace CertiLean.EndToEnd.Written
open Lean Lean.Compiler.LCNF Closing
open CertiLean.CompCert.V318 Concrete Concrete.Runtime Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- The stored scalar starts at the first byte past the object fields. -/
def code (d : LetDecl .impure) (count : Nat) (y : FVarId) (type : Expr) : Code .impure :=
  .let d (.sset d.fvarId count 0 y type (.return d.fvarId))

/-- Additional local declarations before the final constructor.
An immediate constructor is boxed, an object allocation must have no
unboxed fields, and the scalar literals are the checked lowering forms. -/
def preparable (d : LetDecl .impure) : Bool :=
  match d.value with
  | .lit l => LiteralLowering.isScalarLiteral l
  | .ctor c xs =>
    if c.size = 0 ∧ c.usize = 0 ∧ c.ssize = 0 then
      xs.isEmpty && decide (c.cidx < 2 ^ 31) && Direct.isObjectType d.type
    else decide (c.usize = 0 ∧ c.ssize = 0)
  | _ => false

/-- Run the declarations in source order. -/
def prepend (ds : List (LetDecl .impure)) (body : Code .impure) : Code .impure :=
  ds.foldr Code.let body

private inductive Preparation (d : LetDecl .impure) : Prop where
  | literal {l : LitValue} (rhs : d.value = .lit l) (ok : LiteralLowering.IsScalarLiteral l)
  | tagged {c : CtorInfo} (rhs : d.value = .ctor c #[])
      (scalar : c.size = 0 ∧ c.usize = 0 ∧ c.ssize = 0)
      (fits : c.cidx < 2 ^ 31) (object : Direct.isObjectType d.type = true)
  | object {c : CtorInfo} {xs : Array (Arg .impure)} (rhs : d.value = .ctor c xs)
      (reference : ¬ (decide (c.size = 0) && decide (c.usize = 0) && decide (c.ssize = 0)) = true)
      (zero : c.usize = 0) (empty : c.ssize = 0)

private theorem preparation {d : LetDecl .impure} (h : preparable d = true) :
    Preparation d := by
  unfold preparable at h
  split at h
  · exact .literal (by assumption) (LiteralLowering.isScalarLiteral_iff.mp h)
  · rename_i c xs _ rhs
    split at h
    · simp only [Bool.and_eq_true, Array.isEmpty_iff, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, fit⟩, object⟩ := h
      exact .tagged rhs (by assumption) fit object
    · rename_i ns
      obtain ⟨u, s⟩ := of_decide_eq_true h
      exact .object rhs (by simp [u, s] at ns ⊢; exact ns) u s
  · contradiction

/-- An actual call preserving counts and scalar data, including the
contents of the new object. Small scalar areas are initialized by
the allocation rule before the generated setter runs. -/
theorem callWith {input : Input} (ready : input.LineCalleeReady)
    (header : input.header = Config.lp64Facts.header)
    {d : LetDecl .impure} {c : CtorInfo} {xs : Array (Arg .impure)}
    {y : FVarId} {type : Expr}
    (ds : List (LetDecl .impure)) (safe : ds.all preparable = true)
    (body : input.code = prepend ds (code d c.size y type))
    (ctor : d.value = .ctor c xs)
    (checked : ScalarSetChain.strip d.fvarId
      (.sset d.fvarId c.size 0 y type (.return d.fvarId)) = .return d.fvarId)
    (present : 0 < c.ssize) (small : c.ssize < 8) (zero : c.usize = 0)
    {p : CertiLean.Runtime.Primitives} (little : p.byteOrder = .little)
    (literal : ds ≠ [] → CertiLean.Runtime.LiteralRefinement p RuntimeLimits.lean64)
    {arguments : List CertiLean.Runtime.Value}
    {s entry last : CertiLean.Runtime.State} {v : CertiLean.Runtime.Value}
    (typed : ParametersTyped input.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model p) input.declaration.params.toList
      arguments (Source.Model.enter s) = some entry)
    (run : Exec (CertiLean.Runtime.model p) .empty entry input.code (.returned v last)) :
    ClightCallRunAt (WithCounts 0 ScalarHeapReady) input.program (dispatcher input.program)
      dispatcherIds input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) s (Source.Model.leave s last) v := by
  let callee := ready.callee input.program (dispatcher input.program)
  have env : ErasedLetProgramEnvironment input.programCertificate input.program
      (dispatcher input.program) callee.declaration callee.directContext callee.lowered.function :=
    ⟨rfl, rfl, callee.functionNames⟩
  have data := dataRuntimeIncludes_dispatcher input.program
  have object : Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context
      input.header := by rw [header]; exact Classical.choice lp64ObjectSetHeader
  have setters : ScalarSetters input.program input.header := by
    rw [header]
    exact ScalarSetters.ofBuild Config.lp64Facts.header_eq
  have box : Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context
      input.header := by rw [header]; exact Classical.choice lp64BoxHeader
  have eq : callee.code = prepend ds (code d c.size y type) := body
  have heap : entry.heap = s.heap := (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have entryTyped : SourceStateTyped callee.directContext entry :=
    SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext s) bound
  refine ClightCallRunAt.of_locatedRecursive callee (primitives := p)
    (pre := WithCounts 0 ScalarHeapReady) (premise := WithCounts 0 ScalarHeapReady)
    ?_ bound entryTyped ?_ run ?_
  · intro reserved _ memory _ locals _ root _
    have returns := callee.returnTypesReady
    rw [eq] at returns ⊢
    unfold code at returns ⊢
    let facts := [CountsReady 0, fun _ _ _ => True, ScalarHeapReady]
    refine LocatedRecursiveWith.of_entryPremises_imp (entryPremises := facts) ?_ ?_
    · intro w t m h a ha
      obtain ⟨counts, scalars⟩ := h _ List.mem_cons_self
      simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact counts
      · trivial
      · exact scalars
    · clear eq body
      induction ds with
      | nil =>
        simp only [prepend, List.foldr_nil] at returns ⊢
        refine LocatedEntryRelation.countedReferenceConstructorLetStripRecursiveStore
          data.constructor data.scalarSet env object setters little ctor ?_
          (headroom := 0) (by decide) (fact := fun _ => True) (nextFact := fun _ => True)
          (fun _ _ _ => trivial) (fun _ _ _ _ step h => step zero small h)
          KeepsScalarStoreExtend.scalarHeap (fun _ _ => trivial) (fun _ _ => trivial) ?_
        · simp [Nat.ne_of_gt present]
        · rw [checked]
          refine LocatedRecursiveWith.of_entryPremises_imp
            (entryPremises := [WithCounts 0 ScalarHeapReady]) ?_ ?_
          · intro w t m h a ha
            obtain rfl := List.mem_singleton.mp ha
            exact ⟨h _ List.mem_cons_self, h _ (by simp)⟩
          · exact LocatedRecursiveWith.returnLocal_at
              (frame := some ⟨reserved, memory, callee.declaration.type⟩)
              (directContext := callee.directContext) (fvarId := d.fvarId)
              (good := WithCounts 0 ScalarHeapReady)
              (fun _ _ _ _ rel freed both =>
                ⟨CountsReady.freeList both.1 rel (fun _ h => localBlock_of_mem_blocksOfLocals h) freed,
                  EmbeddedConstructorScalarHeapRelation.freeLocals both.2 rel freed⟩)
              returns.letDecl_next.scalarSet_next.returned
      | cons localDecl ds ih =>
        change ReturnTypeReadiness.CodeReady _ _ (.let localDecl (prepend ds _)) at returns
        obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp safe
        have lit := literal (by simp)
        have rest := ih tail (fun _ => lit) returns.letDecl_next
        change LocatedRecursiveWith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.let localDecl (prepend ds _)) _ _ _
        cases preparation head with
        | literal rhs ok =>
          exact LocatedEntryRelation.countedScalarLiteralLetRecursiveWith
            (certified := input.programCertificate) (functionDeclaration := callee.declaration)
            ⟨env.directContext_eq⟩ lit rhs ok (fun _ _ => trivial)
            (fun located edge kept => ScalarHeapReady.keepsLetAssign
              located.entry.invariant.state.runtime edge.child.entry.invariant.state.runtime
              (CertiLean.Runtime.State.write_heap _ _ _) (.refl _)
              (Memory.State.PreservesExistingBlocks.refl _)
              edge.execution.targetExecution.destinationLookup edge.execution.targetExecution.assignment kept)
            rest
        | tagged rhs scalar fits isObject =>
          exact LocatedEntryRelation.countedBoxedScalarLetRecursiveWith env box lit
            (by rw [rhs]; exact .constructor scalar) fits isObject (fun _ _ => trivial)
            (fun located edge kept => ScalarHeapReady.keepsLetAssign
              located.entry.invariant.state.runtime edge.child.entry.invariant.state.runtime
              (CertiLean.Runtime.State.write_heap _ _ _) edge.execution.targetExecution.allocationExtension
              edge.execution.targetExecution.callPreservation
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult kept)
            rest
        | object rhs reference u z =>
          exact LocatedEntryRelation.countedReferenceConstructorLetRecursiveScalar
            (certified := input.programCertificate) (functionDeclaration := callee.declaration)
            data.constructor env.checkedProgramInput env.directContext_eq env.functionNames object
            rhs reference (headroom := 0) (by decide) (fun _ _ _ => trivial)
            (fun _ _ _ _ step h => step u (by omega) h) rest
  · intro _ _ _ _ _ rel both ext kept
    have counts := CountsReady.keepsPreserveTarget 0 rel ext kept both.1
    have scalars := ScalarHeapReady.keepsPreserveTarget rel ext kept both.2
    unfold WithCounts CountsReady ScalarHeapReady
    rw [heap]
    exact ⟨counts, scalars⟩
  · exact fun _ _ both => both

/-- An actual call preserving counts and scalar data, including the
contents of the new object. Small scalar areas are initialized by
the allocation rule before the generated setter runs. -/
theorem call {input : Input} (ready : input.LineCalleeReady)
    (header : input.header = Config.lp64Facts.header)
    {d : LetDecl .impure} {c : CtorInfo} {xs : Array (Arg .impure)}
    {y : FVarId} {type : Expr}
    (body : input.code = code d c.size y type)
    (ctor : d.value = .ctor c xs)
    (checked : ScalarSetChain.strip d.fvarId
      (.sset d.fvarId c.size 0 y type (.return d.fvarId)) = .return d.fvarId)
    (present : 0 < c.ssize) (small : c.ssize < 8) (zero : c.usize = 0)
    {p : CertiLean.Runtime.Primitives} (little : p.byteOrder = .little)
    {arguments : List CertiLean.Runtime.Value}
    {s entry last : CertiLean.Runtime.State} {v : CertiLean.Runtime.Value}
    (typed : ParametersTyped input.declaration.params.toList arguments)
    (bound : bindParams (CertiLean.Runtime.model p) input.declaration.params.toList
      arguments (Source.Model.enter s) = some entry)
    (run : Exec (CertiLean.Runtime.model p) .empty entry input.code (.returned v last)) :
    ClightCallRunAt (WithCounts 0 ScalarHeapReady) input.program (dispatcher input.program)
      dispatcherIds input.function (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) s (Source.Model.leave s last) v :=
  callWith ready header [] rfl body ctor checked present small zero little (by simp)
    typed bound run

end CertiLean.EndToEnd.Written
