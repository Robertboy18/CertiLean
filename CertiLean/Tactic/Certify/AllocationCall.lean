/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.BuildText
public import CertiLean.Contract.Exact.Scalar
public import CertiLean.Contract.Scalar.Empty
public import CertiLean.Tactic.Certify.Array.WriteCall
public import CertiLean.Tactic.Certify.Fresh.Foreign
public import CertiLean.Tactic.Certify.Route.Tie

/-!
# Allocations from a single tagged argument

The double array and the build strings need no existing heap argument.
Each operation allocates one source object and preserves the counted heap.
The contract of a build string leaves the memory after the call open. Every
outcome that it admits refines the step (`ForeignCalls.eachOf`).
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.AllocationCall

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (FreshCall ScalarKind)
open Contract (floatArrayEmptyEntry)

/-- The runtime entry follows the source operation. -/
def entry : FreshCall → Contract.Entry
  | .floatArray => floatArrayEmptyEntry
  | .build q => Contract.Build.entry q

/-- The declaration in the emitted translation unit. -/
def callee (op : FreshCall) : Clight.Fundef := (entry op).fundef

/-- Only declarations actually present in the unit have to match. -/
def Externals (program : CheckedProgram) : Prop :=
  ∀ op : FreshCall,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

variable {need : RouteConfig} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {base : BlockAllocation}

/-- The header can be read and its count updated. The live prefix is empty,
so none of the scalar-array reads requires an initialized data slot. -/
theorem arrayFresh {m : Memory.State} {b : Block} {c : Nat} {alloc : BlockAllocation}
    (small : c < ScalarKind.float.capacityLimit)
    (layout : Contract.ScalarReserve.Layout .float m b 0 c) :
    CountsReady.Fresh 0 alloc (ScalarKind.float.empty c) m b ∧
      RouteTie.Fresh need code strings ghost alloc (ScalarKind.float.empty c) m b := by
  refine ⟨CountsReady.Fresh.one rfl layout.count ?_, {
      released := fun _ => .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .scalarArray,
        .inr (.inl ⟨rfl, _, _, _, _, rfl⟩)⟩))))
      scalarHeaders := ?_
      others := fun _ _ valid => ?_
      floatArrays := fun _ _ _ _ eq => by cases eq; exact layout.empty }⟩
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨?_, by decide⟩
    apply m.rangePermission_of_subrange _ _ _ _ _ _ _ layout.write <;>
      simp [Source.Claim.arrayDataOffset, ScalarKind.offset, Memory.chunkSize] <;> omega
  · rintro _ _ (⟨_, _, _, _, _, eq⟩ | ⟨rfl, _⟩ | ⟨_, _, _, eq, _⟩) _
    · cases eq
    · exact Contract.ScalarReserve.special .float (bytes := 0) layout.tag layout.capacity
        (ScalarKind.capacity_fits small).2 layout.allocation layout.free
    · cases eq
  · exact .ofHeaderWord valid
      (by change CertiLean.Runtime.SpecialTag.scalarArray.encode < UInt32.size; decide) layout.tag
      (extractBitfield_setHeaderTagOther _ _ _ (by decide))

/-- The header and empty live prefix supplied by a fresh double array. -/
def EmptyArray (_ : BlockAllocation) (o : CertiLean.Runtime.HeapObject)
    (m : Memory.State) (b : Block) : Prop :=
  ∃ c, o = ScalarKind.float.empty c ∧ c < ScalarKind.float.capacityLimit ∧
    Contract.ScalarReserve.Layout .float m b 0 c

/-- The ordinary counted tie admits this fresh array. -/
theorem keepsEmpty (framed : ghost.Framed) :
    KeepsAllocation EmptyArray (WithCounts 0 (RouteTie need code strings ghost base)) := by
  apply ((CountsReady.keepsAllocation 0).and (RouteTie.keepsAllocation framed)).mono
  rintro _ _ _ _ ⟨_, rfl, small, layout⟩
  exact arrayFresh small layout

/-- The double array has one outcome, at the next block. -/
private theorem floatArray {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : KeepsAllocation EmptyArray good) {c : Nat}
    (small : c < ScalarKind.float.capacityLimit) {s : CertiLean.Runtime.State} :
    RuleRefines good ids
      (floatArrayEmptyEntry.rule ghost) [.tagged c] s (s.allocate (ScalarKind.float.empty c)).1
      (.heap s.next) := by
  intro reserved allocation memory words relation held valid related
  cases related with
  | cons head rest =>
    cases rest
    obtain ⟨_, rfl⟩ := head.bound_of_tagged
    obtain ⟨out, rule, made⟩ := Contract.floatArrayEmpty_model ghost memory small
    have changed : ObjectAllocationMemory memory out := by
      refine ⟨made.frame.2, ?_, made.frame.1⟩
      rw [Memory.State.validBlock, made.frame.1, FrontendHelpers.positiveSucc_toNat]
      exact Nat.lt_succ_self _
    have object : (ScalarKind.float.empty c).Valid RuntimeLimits.lean64 :=
      ⟨Nat.zero_lt_succ _, rfl, .inl rfl, by decide, Nat.zero_le _, rfl⟩
    obtain ⟨steps, pointer⟩ := StepsTo.allocate keeps relation held valid object
      (fun _ _ _ eq => by cases eq) changed ⟨c, rfl, small, made.layout⟩
    exact ⟨_, _, out, rule, steps, pointer⟩

/-- All outcomes preserve the caller's invariant when it admits
fresh double arrays and the actual returned text blocks. -/
theorem refinesWith {ids : ProjectionHeaderClight.Identifiers}
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (law : ForeignCalls.Laws ghost base fresh good)
    (keeps : KeepsAllocation EmptyArray (WithCounts 0 good))
    {op : FreshCall} {vs s t r} (step : op.Step vs s t r) :
    EntryRefines (WithCounts 0 good) ids (entry op) ghost
      (presentBy op.dropped vs) s t r := by
  obtain ⟨c, small, rfl, rfl, rfl⟩ := step
  cases op with
  | floatArray => exact .of_part rfl (floatArray keeps small).each
  | build q =>
    refine .of_part rfl fun reserved allocation memory words relation held valid related => ?_
    change allocation.ArgumentsRelation [.tagged c] words at related
    cases related with
    | cons head rest =>
      cases rest
      obtain ⟨_, rfl⟩ := head.bound_of_tagged
      obtain rfl : c = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
      obtain ⟨_, _, -, witness⟩ := Contract.Returned.printed (ghost := ghost)
        (args := [.long (taggedWord 0)]) memory q.literal q.wellFormed.2
      have ⟨⟨v, out, returned⟩, each⟩ := ForeignCalls.eachOf (x := .text q.literal) (args := [])
        (words := [.long (taggedWord 0)]) law.insert law.table.jump relation held valid rfl
        q.wellFormed.2 law.text ⟨_, _, witness⟩
      exact ⟨⟨v, out, ⟨rfl, returned⟩, trivial⟩, fun v out ran => each v out ran.1.2⟩

/-- Both allocations yield the next source address, preserve all old addresses
and leave the counted invariant intact at each reachable caller state, for every
outcome of the contract. -/
theorem refines {ids : ProjectionHeaderClight.Identifiers} (framed : ghost.Framed)
    {op : FreshCall} {vs s t r} (step : op.Step vs s t r) :
    EntryRefines (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids (entry op) ghost.headed
      (presentBy op.dropped vs) s t r :=
  refinesWith (ForeignCalls.laws framed) (keepsEmpty framed.headed) step

end CertiLean.Tactic.Certify.AllocationCall
