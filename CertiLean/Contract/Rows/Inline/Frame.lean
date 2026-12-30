/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.StepsTo
public import CertiLean.Contract.Rows.Inline.Contracted
public import CertiLean.Simulation.Concrete.Body.Once.Mark

/-!
# Allocation by an external call inside a header body
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Frame

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC Simulation

variable {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {entry later : BlockAllocation} {s s' : CertiLean.Runtime.State}
  {m body now out final : Memory.State}

/-- Keep the caller's reserved objects and all local blocks allocated by the
function's own entry. Later calls may allocate above this frame. -/
def guardBlocks (reserved : Block → Prop) (m body : Memory.State) (b : Block) : Prop :=
  reserved b ∨ ¬m.validBlock b ∧ body.validBlock b

/-- The new frame is disjoint from the images of all old addresses. -/
theorem protect (rel : AllocationStateRelation ids reserved entry s m) :
    AllocationStateRelation ids (guardBlocks reserved m body) entry s m where
  sourceNext_eq := rel.sourceNext_eq
  targetNext_eq := rel.targetNext_eq
  sourceWellFormed := rel.sourceWellFormed
  avoidsReserved := by
    rintro a lt (held | ⟨fresh, -⟩)
    · exact rel.avoidsReserved a lt held
    · exact rel.reserveFrontier.avoidsReserved a lt (Nat.le_of_not_lt fresh)
  constructors := rel.constructors

/-- On exit, the whole source heap is disjoint from the freed blocks, including
objects allocated by the callee. Transport the tie through this agreement. -/
theorem leave (jumps : KeepsJumpUp good)
    (valid : ∀ block, reserved block → m.validBlock block)
    (enters : m.PreservesExistingBlocks now) (extendsWorld : entry.Extends later)
    {world : BlockAllocation}
    (step : StepsTo good ids (guardBlocks reserved m body) later now world s' out)
    (leaves : Leaves m body out final) :
    StepsTo good ids reserved entry m world s' final := by
  have rel := step.relation
  have agree (a : SourceAddress) (lt : a < world.sourceNext) :
      out.AgreesAt final (world.embedding a) := by
    apply leaves.agrees
    by_cases h : m.validBlock (world.embedding a)
    · exact .inl h
    · exact .inr fun seen => rel.avoidsReserved a lt (.inr ⟨h, seen⟩)
  refine ⟨extendsWorld.trans step.extension, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [leaves.frontier]
    exact Nat.le_trans enters.frontierMonotone step.frame.frontierMonotone
  · exact fun b atB => (enters.agrees b (valid _ atB)).trans <|
      (step.frame.agrees b (.inl atB)).trans (leaves.agrees b (.inl (valid _ atB)))
  · exact ⟨rel.sourceNext_eq, leaves.frontier.trans rel.targetNext_eq,
      rel.sourceWellFormed, fun a lt h => rel.avoidsReserved a lt (.inl h),
      rel.constructors.ofAgreesAt (fun _ _ found => rel.heapAddressBelow found)
        leaves.frontier agree⟩
  · exact jumps rel rfl (.refl _) (by rw [leaves.frontier]; exact Nat.le_refl _)
      (fun a _ found => agree a (rel.heapAddressBelow found)) step.tied

/-- Apply any external refinement after a sequence of calls that preserve
existing blocks. New allocations are made at the current frontier. The same
witness works for every permitted teardown of the caller's local frame. -/
theorem invoke (jumps : KeepsJumpUp good)
    {rule : List Value → Memory.State → Value → Memory.State → Prop}
    {args : List CertiLean.Runtime.Value} {v : CertiLean.Runtime.Value} {vs : List Value}
    (refines : RuleRefines good ids rule args s s' v)
    (rel : AllocationStateRelation ids reserved entry s m) (held : good entry s m)
    (valid : ∀ block, reserved block → m.validBlock block)
    (related : entry.ArgumentsRelation args vs)
    (entered : m.PreservesExistingBlocks body) (kept : body.PreservesExistingBlocks now) :
    ∃ word after, rule vs now word after ∧
      now.PreservesBlocksOutside
        (fun block => m.validBlock block ∨ body.nextBlock.toNat ≤ block.toNat) after ∧
      ∀ final, Leaves m body after final →
        ∃ world, StepsTo good ids reserved entry m world s' final ∧
          world.ValueRelation v word := by
  have same := entered.trans kept
  obtain ⟨current, ext, -, framed⟩ := (protect (body := body) rel).preserveTarget same
  have ready := jumps.keepsPreserveTarget rel ext same held
  have safe : ∀ block, guardBlocks reserved m body block → now.validBlock block := by
    rintro block (old | ⟨-, localBlock⟩)
    · exact same.validBlock (valid _ old)
    · exact kept.validBlock localBlock
  obtain ⟨word, world, after, call, step, returns⟩ :=
    refines framed ready safe (.transport ext related)
  refine ⟨word, after, call, ⟨step.frame.frontierMonotone, ?_⟩,
    fun _ left => ⟨world, leave jumps valid same ext step left, returns⟩⟩
  intro block _ outside
  exact step.frame.agrees block (.inr ⟨fun h => outside (.inl h),
    Nat.lt_of_not_ge fun h => outside (.inr h)⟩)

/-- Postcondition of a call from the caller's perspective. The world can grow
to accommodate new runtime objects and private activation records. -/
def Result (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (reserved : Block → Prop)
    (entry : BlockAllocation) (m : Memory.State) (s' : CertiLean.Runtime.State)
    (v : CertiLean.Runtime.Value) (out : Memory.State) (w : Value) : Prop :=
  ∃ world, StepsTo good ids reserved entry m world s' out ∧ world.ValueRelation v w

/-- Use the same postcondition for a path implemented entirely by inline writes.
The only additional allocations in this case are private to the Clight call. -/
theorem written {p : CheckedProgram} {rt : Runtime.Interface}
    {f : Clight.Function} {vs : List Value} {v : CertiLean.Runtime.Value} {word : Value}
    (jumps : KeepsJumpUp good) (valid : ∀ block, reserved block → m.validBlock block)
    (step : StepsTo good ids reserved entry m later s' out) (related : later.ValueRelation v word)
    (updates : Updates p rt m f vs out word) :
    ∃ final, Result good ids reserved entry m s' v final word ∧
      CallReturnsBack p rt f vs m final word := by
  obtain ⟨final, kept, returns⟩ := updates.meets
  obtain ⟨world, ext, -, rel⟩ := step.relation.preserveTarget kept
  exact ⟨final, ⟨world, ⟨step.extension.trans ext, step.frame.trans <|
    kept.preservesReservedBlocks fun b h => step.frame.validBlock (valid b h),
    rel, jumps.keepsPreserveTarget step.relation ext kept step.tied⟩,
    .transport ext related⟩, returns⟩

end CertiLean.Tactic.Header.Inline.Frame
