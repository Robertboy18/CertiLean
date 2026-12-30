/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Simulation.Concrete.Closure.ArgumentArray
public import CertiLean.Simulation.Entry.Args

/-! # Argument values in the locals of a boxed entry

Each local is written once. The stores are to the fresh blocks allocated
for the locals, so they preserve both the argument array and the caller.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ArgumentArray

open Lean Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/-- The local identifier chosen by the actual emitter and lowering. -/
def parameterId (entry : Param .impure × Nat) : Clight.Ident :=
  LP64ClightContext.sourceIdentifier (Direct.binderName entry.1.binderName)

/-- A completed unpacking prefix has preserved every block already valid
at the call. Each destination local now contains its argument. -/
structure Loaded (prepared : Memory.State) (values : Nat → Value)
    (locals : ClightSemantics.LocalEnvironmentData Block) (entries : List (Param .impure × Nat))
    (initial current : Memory.State) : Prop where
  kept : prepared.PreservesExistingBlocks current
  read : ∀ entry ∈ entries, ∃ block,
    locals (parameterId entry) =
      some (block, ToClight.pointerType LP64ClightContext.context.leanObjectType) ∧
    current.load .int64 block 0 = some (values entry.2)
  other : ∀ {id block ty}, locals id = some (block, ty) → id ∉ entries.map parameterId →
    initial.AgreesAt current block

/-- The stores of the generated prefix leave the selected arguments in
their corresponding locals. The explicit check of destination names
prevents a later store from overwriting an earlier argument. -/
theorem loaded
    {program : CheckedProgram} {runtime : Runtime.Interface} {direct : Direct.Context}
    {binding : ToClight.State}
    {generated : GeneratedLocalBindingCertificate LP64ClightContext.context
      binding (.pointer .leanObjectPointer) "_args"}
    {functionEntry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {entries : List (Param .impure × Nat)}
    {suffix statements : List Clight.Statement} {surface : List Surface.Statement}
    {startState finalState : ToClight.State}
    {memory prepared : Memory.State} {initial current : (clightModel program runtime).Memory}
    {values : Nat → Value} {count : Nat}
    (resources : GeneratedBoxedArgumentExecutionResources direct (clightModel program runtime)
      LP64ClightContext.context generated functionEntry function continuation locals temps
      memory.nextBlock Offset.zero suffix entries surface startState statements finalState
      initial current)
    (ready : Prefix memory values count count prepared)
    (fits : 8 * count ≤ 2 ^ 64)
    (canonical : ∀ i < count, Scalar.CanonicalFor (.pointer .void {}) (values i))
    (distinct : locals.BlocksInjective)
    (fresh : ∀ {id block ty}, locals id = some (block, ty) → ¬ prepared.validBlock block)
    (preserved : prepared.PreservesExistingBlocks initial)
    (bounded : ∀ entry ∈ entries, entry.2 < count)
    (unique : (entries.map parameterId).Nodup) :
    Loaded prepared values locals entries initial current := by
  induction resources with
  | nil state memory =>
    exact ⟨preserved, by simp, fun {_ block _} _ _ => Memory.State.AgreesAt.refl memory block⟩
  | @cons entry entries surfaceStatement surfaceStatements
      initialLoweringState middleLoweringState finalLoweringState
      tailClightStatements initialMemory middleMemory finalMemory
      destinationIdentifier destinationBlock indexExpression elementType
      rightValue head argumentCertificate destinationLookup
      elementDereference castedValue assignment tail tailNonempty ih =>
    have name : parameterId entry = destinationIdentifier :=
      Option.some.inj (boxedArgumentEntry_destinationIdentifier head)
    have element : elementType = ToClight.pointerType LP64ClightContext.context.leanObjectType :=
      Except.ok.inj ((boxedArgumentEntry_elementType head).symm.trans (by
        simp [Surface.CType.leanObjectPointer, ToClight.ofType, ToClight.pointerType, Bind.bind,
          Pure.pure, Except.bind, Except.pure]))
    subst elementType
    have below := bounded entry (by simp)
    have read := (ready.extend preserved).dereference program runtime fits entry.2 below
    have same : rightValue = values entry.2 :=
      Option.some.inj (elementDereference.symm.trans read)
    subst rightValue
    change Memory.State.storePointer initialMemory .int64 destinationBlock Offset.zero
      (values entry.2) = some middleMemory at assignment
    have store : Memory.State.store initialMemory .int64 destinationBlock 0 (values entry.2) =
        some middleMemory := (Memory.State.storePointer_eq initialMemory .int64 destinationBlock
          Offset.zero (values entry.2)).symm.trans assignment
    obtain ⟨absent, uniqueTail⟩ := List.nodup_cons.mp unique
    have after := ih (preserved.store (fresh destinationLookup) store)
      (fun e mem => bounded e (List.mem_cons_of_mem _ mem)) uniqueTail
    refine ⟨after.kept, ?_, ?_⟩
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | later
      · refine ⟨destinationBlock, name.symm ▸ destinationLookup, ?_⟩
        have kept := after.other destinationLookup (name ▸ absent)
        rw [← kept.load .int64 0]
        exact (Memory.State.load_store_same store).trans
          (congrArg some (Memory.decode_encode_of_canonical (type := .pointer .void {}) rfl
            (canonical _ below)))
      · exact after.read e later
    · intro id block ty lookup untouched
      have different : id ≠ parameterId entry := fun eq => untouched (List.mem_cons.mpr (.inl eq))
      have later : id ∉ entries.map parameterId := fun mem => untouched (List.mem_cons_of_mem _ mem)
      have ne : block ≠ destinationBlock :=
        fun same => different ((distinct lookup destinationLookup same).trans name.symm)
      exact (Memory.State.store_agreesAt_of_ne ne store).trans (after.other lookup later)

end CertiLean.CompCert.V318.Concrete.Runtime.ArgumentArray
