/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.PartialArguments
public import CertiLean.EndToEnd.Closing.Counted

/-!
# Execution of a partial application

Construct a closure at a fresh block. Its code field points to the selected
global declaration, and all the captured arguments survive the return.
-/

@[expose] public section

namespace CertiLean.EmitC.Partial
open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open CertiLean.Runtime.Header.Inline EndToEnd Source.Claim
open GeneratedMain RuntimeRefinement DirectCall Callback ClosureRuntimeLayer
local notation "ctx" => LP64ClightContext.context

variable {i : Closing.Input} {rt : Interface} {locals : LocalEnvironment (clightModel i.program rt)}
  {m start current : Memory.State} {fnBlock : Block} {arity : Nat} {vs xs : List Value}
  {var : Clight.Ident → Clight.CType → Option Value} {dst : Clight.Ident}
  {initial : TempEnvironment (clightModel i.program rt)}

/-- Returning the closure frees the local variables only. All of the
caller's blocks and every field of the constructed object survive. -/
theorem Building.finish
    (built : Building i rt locals m start dst var (.pointer fnBlock Offset.zero) arity vs.length vs current)
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals initial start)
    (ret : i.function.returnType = object)
    (decoded : ∀ v ∈ vs, Memory.decode .int64 (Memory.encode .int64 v) = v)
    (temps : TempEnvironment (clightModel i.program rt)) :
    ∃ final tr, m.PreservesExistingBlocks final ∧
      ClosureObject final start.nextBlock 1 (.pointer fnBlock Offset.zero) arity vs ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (.return (some (.variable dst object))) .stop locals temps current) tr
        (.returning (.pointer start.nextBlock Offset.zero) .stop final) := by
  have obj := ClosureConstruction.closureObject decoded built.construction
  obtain ⟨final, free⟩ := built.frame.allocated.freeLocalsExists
    (Memory.functionEntry_localBlocksInjective i.program rt entry)
  have kept := built.frame.preserves.preservesExistingBlocks (by
    rintro b valid rfl
    exact Nat.lt_irrefl _ ((Memory.functionEntry_preservesExistingBlocks i.program rt entry).validBlock valid))
  refine ⟨final, _, kept.freeList (Memory.functionEntry_blocksOfLocalsFresh i.program rt entry) free,
    obj.ofAgreesAt (Memory.State.freeList_agreesAt_of_blocks_ne ?_ free) ?_,
    .single (.returnSome (built.frame.evalVar temps _ _ _ built.pointer) (by rw [ret]; rfl) free)⟩
  · intro range member
    obtain ⟨_, _, found⟩ := localBlock_of_mem_blocksOfLocals member
    exact Ne.symm (built.frame.localsOutside found)
  · unfold Memory.State.validBlock
    rw [Memory.State.nextBlock_freeList free]
    exact obj.valid

/-- The callee's address, cast to the pointer accepted by the allocator. -/
def pointer (name : Clight.Ident) (df : Clight.Fundef) : Clight.Expr :=
  .cast (.variable name (fundefType df)) RuntimeHeaderClight.voidPointerType

/-- A top-level function cannot be shadowed by a local here. The LP64 cast
does not alter its address. -/
theorem address {name : Clight.Ident} {df : Clight.Fundef}
    (global : LeanObjectTagClight.FunctionDefinitionResolution
      (clightModel i.program rt) name df)
    (absent : locals.lookup name = none) :
    EvalExpr (clightModel i.program rt) locals initial start (pointer name df)
      (.pointer global.block Offset.zero) := by
  refine .cast (.lvalue (.global absent global.symbol)
    ((Laws.globalEnvironment i.program rt start).fundefDereference df global.block)) ?_
  cases df <;> rfl

/-- Keep only readable object words. No encoding is required for the
parameters that this wrapper ignores. -/
def words (locals : LocalEnvironment (clightModel i.program rt)) (m : Memory.State)
    (x : Clight.Ident) (t : Clight.CType) : Option Value := do
  let (b, ty) ← locals.lookup x
  if Program.declarationTypeBEq object t && Program.declarationTypeBEq object ty then
    m.load .int64 b 0
  else none

/-- The wrapper's actual locals at entry form a frame for all object reads. -/
theorem wordFrame
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals initial start) :
    FrameMemory i.program rt locals m start (words (i := i) (rt := rt) locals start) := by
  refine ⟨(Memory.ActiveLocals.ofEntry entry).allocated,
    Memory.functionEntry_preservesExistingBlocks i.program rt entry, ?_⟩
  intro x t v h
  unfold words at h
  cases found : locals.lookup x with
  | none => simp [found] at h
  | some pair =>
    obtain ⟨b, ty⟩ := pair
    rw [found] at h
    change (if (Program.declarationTypeBEq object t && Program.declarationTypeBEq object ty) then
      start.load .int64 b 0 else none) = some v at h
    by_cases eq : (Program.declarationTypeBEq object t && Program.declarationTypeBEq object ty) = true
    · obtain ⟨same, right⟩ := Bool.and_eq_true _ _ |>.mp eq
      obtain rfl := (Program.eq_of_declarationTypeBEq same).symm
      obtain rfl := (Program.eq_of_declarationTypeBEq right).symm
      exact ⟨b, rfl, h⟩
    · rw [ite_eq_right eq] at h
      contradiction

/-- Each selected parameter holds exactly its supplied word, even when
other arguments have the same value. -/
theorem supplies {names : List Clight.Ident}
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals initial start)
    (members : Passes i.program rt i.function.parameters xs names vs)
    (casts : ∀ v ∈ vs, CastedValue (clightModel i.program rt) object v) :
    List.Forall₂ (fun n v => words (i := i) (rt := rt) locals start n object = some v) names vs := by
  induction members with
  | nil => exact .nil
  | cons member _ ih =>
    have cast := casts _ List.mem_cons_self
    obtain ⟨block, found, load⟩ := entry.parameterDereference (Laws.assignmentSeparation i.program rt)
      (Memory.functionEntry_localBlocksInjective i.program rt entry) member
      ((Laws.byValueAssignment i.program rt).byValueReadback (.pointer _ _) cast)
    refine .cons ?_ (ih (fun _ h => casts _ (List.mem_cons_of_mem _ h)))
    unfold words
    rw [found]
    exact load

/-- Name of the LP64 allocator for a function and its fixed arguments. -/
def allocId := LP64ClightContext.sourceIdentifier PartialApplicationHeaderClight.allocationName

/-- The arguments of the `lean_alloc_closure` call in the C model. -/
def args (l : Layout) (df : Clight.Fundef) (arity count : Nat) : List Clight.Expr :=
  [pointer l.callee df, emittedNatLiteralClightExpr ctx arity, emittedNatLiteralClightExpr ctx count]

/-- Allocator call and assignment of its return value to the destination. -/
def allocation (l : Layout) (df : Clight.Fundef) (arity count : Nat) : Clight.Statement :=
  .sequence (.sequence .skip (.call (some l.tmp)
    (.variable allocId (PartialApplicationHeaderClight.allocationFunctionType ctx))
    (args l df arity count))) (.assign (.variable l.dst object) (.tempVariable l.tmp object))

/-- Recording the result pointer preserves every selected operand. -/
private theorem keepReads {names : List Clight.Ident} {before after : Clight.Ident → Option Value}
    (reads : List.Forall₂ (fun n v => before n = some v) names vs)
    (kept : ∀ n ∈ names, after n = before n) :
    List.Forall₂ (fun n v => after n = some v) names vs := by
  induction reads with
  | nil => exact .nil
  | cons read _ ih =>
    exact .cons ((kept _ List.mem_cons_self).trans read)
      (ih fun n h => kept n (List.mem_cons_of_mem _ h))

/-- Behavior of the allocator on one code pointer and one closure shape.
No other primitive, arity or number of fixed arguments is prescribed. -/
def Allocates (rt : Interface) (code : Block) (arity count : Nat) : Prop :=
  ∀ {m u : Memory.State}, count < arity → arity < 2 ^ 16 →
    closureAllocationMemory m (.pointer code Offset.zero) arity count = some u →
    rt.externalCall (allocationExternal ctx)
      [.pointer code Offset.zero, constructorNaturalValue arity, constructorNaturalValue count]
      m rt.emptyTrace (.pointer m.nextBlock Offset.zero) u

/-- The general closure layer supplies each individual allocation. -/
theorem allocates {code : Block} {count : Nat} (layer : ClosureRuntimeLayer.Includes rt) :
    Allocates rt code arity count := by
  intro m u lt fit transition
  exact layer.allocation (by omega) lt (by change arity < 4294967296; omega) transition

/-- The allocation instruction in any active frame, before the result
is saved. In particular, earlier stores to locals are allowed. -/
theorem request {l : Layout} {df : Clight.Fundef} {count : Nat}
    (target : ExternalTarget i.program i.function allocId (allocationExternal ctx)
      PartialApplicationHeaderClight.allocationParameters object Clight.defaultCallingConvention)
    (free : locals.lookup allocId = none)
    (global : LeanObjectTagClight.FunctionDefinitionResolution (clightModel i.program rt) l.callee df)
    (absent : locals.lookup l.callee = none)
    (runtime : Allocates rt global.block arity count)
    (lt : count < arity) (fit : arity < 2 ^ 16)
    (temps : TempEnvironment (clightModel i.program rt)) (start : Memory.State) :
    ∃ allocated,
      closureAllocationMemory start (.pointer global.block Offset.zero) arity count = some allocated ∧
      ∀ k, ∃ tr, Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (.call (some l.tmp)
          (.variable allocId (PartialApplicationHeaderClight.allocationFunctionType ctx))
          (args l df arity count)) k locals temps start) tr
        (.executing i.function .skip k locals
          (temps.set l.tmp (.pointer start.nextBlock Offset.zero)) allocated) := by
  obtain ⟨allocated, alloc⟩ := exists_closureAllocationMemory start
    (.pointer global.block Offset.zero) arity count
  have invoked := runtime lt fit alloc
  have a := emittedConstructorNaturalCast i.program rt arity start
  have c := emittedConstructorNaturalCast i.program rt count start
  rw [emittedConstructorNaturalValue_of_lt (by omega)] at a c
  have inputs : EvalExprList (clightModel i.program rt) locals temps start (args l df arity count)
      PartialApplicationHeaderClight.allocationParameters
      [.pointer global.block Offset.zero, constructorNaturalValue arity, constructorNaturalValue count] :=
    .cons (address (i := i) (rt := rt) global absent) rfl
      (.cons (evalEmittedNatLiteral _ _ _ _ _ _) a
        (.cons (evalEmittedNatLiteral _ _ _ _ _ _) c .nil))
  exact ⟨allocated, alloc, fun _ => ⟨_, target.callSteps (runtime := rt) (result := some l.tmp)
    free inputs invoked⟩⟩

/-- The expression whose address is captured is the declared callee. No
temporary or operand may replace it. -/
theorem allocate {l : Layout} {df : Clight.Fundef} {count : Nat} {names : List Clight.Ident}
    (entry : FunctionEntry1 (clightModel i.program rt) (allocator i.program rt)
      i.function xs m locals initial start)
    (members : Passes i.program rt i.function.parameters xs names vs)
    (casts : ∀ v ∈ vs, CastedValue (clightModel i.program rt) object v)
    (layer : ClosureRuntimeLayer.Includes rt)
    (target : ExternalTarget i.program i.function allocId (allocationExternal ctx)
      PartialApplicationHeaderClight.allocationParameters object Clight.defaultCallingConvention)
    (global : LeanObjectTagClight.FunctionDefinitionResolution (clightModel i.program rt) l.callee df)
    (absent : locals.lookup l.callee = none)
    (localVar : (l.dst, object) ∈ i.function.parameters ++ i.function.variables)
    (different : l.dst ∉ names)
    (lt : count < arity) (fit : arity < 2 ^ 16)
    (k : Continuation (clightModel i.program rt)) :
    ∃ assigned var temps tr,
      Building i rt locals m start l.dst var (.pointer global.block Offset.zero) arity count [] assigned ∧
      List.Forall₂ (fun n v => var n object = some v) names vs ∧
      Steps (clightModel i.program rt) (Laws.Clight1FunctionEntry i.program rt)
        (.executing i.function (allocation l df arity count) k locals initial start) tr
        (.executing i.function .skip k locals temps assigned) := by
  obtain ⟨allocated, alloc, call⟩ := request (i := i) (l := l) target
    (entry.localAbsent target.absent) global absent (allocates layer) lt fit initial start
  obtain ⟨_, call⟩ := call (.sequence (.assign (.variable l.dst object) (.tempVariable l.tmp object)) k)
  have keep := closureAllocationMemory_preservesExistingBlocks alloc
  have frame := (wordFrame entry).preserved keep
  obtain ⟨b, found⟩ := entry.localLookup localVar
  let ptr := Value.pointer start.nextBlock Offset.zero
  obtain ⟨assigned, set⟩ := (Memory.LocalAllocationInvariant.toStoresAvailable (runtime := rt)
    frame.allocated).scalar (value := ptr) (.pointer _ _) found
  have saved := frame.assignBy Program.eq_of_declarationTypeBEq entry found
    (.pointer _ _) (v := ptr) (fun _ => rfl) set
  have fresh : ∀ {x b t}, locals.lookup x = some (b, t) → b ≠ start.nextBlock := by
    rintro x b t h rfl
    exact Nat.lt_irrefl _ ((Memory.ActiveLocals.ofEntry entry).allocated.blockValid h)
  have created := (ClosureConstruction.ofInitialization (.allocation alloc)).assignOther
    (Ne.symm (fresh found)) set
  refine ⟨assigned, _, _, _, ⟨saved.toOwned _ fresh, ?_, created⟩, ?_,
    .cons .sequence <| .cons .sequence <| .cons .skipSequence <|
      call.trans <| .cons .skipSequence <|
          .single (.assign (.local found) Tactic.ClightSteps.EvalExpr.temp_set_self rfl set)⟩
  · exact ite_eq_left (Eq.refl l.dst)
  · have reads := supplies entry members casts
    refine keepReads (before := fun n => words (i := i) (rt := rt) locals start n object) reads ?_
    intro x hx
    have ne : x ≠ l.dst := by rintro rfl; exact different hx
    exact ite_eq_right ne

end CertiLean.EmitC.Partial
