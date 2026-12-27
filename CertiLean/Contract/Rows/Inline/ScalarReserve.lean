/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Contract.Rows.Inline.UpdateBodies

public import CertiLean.Contract.IntOfNat
public import CertiLean.Contract.Rows.Inline.NewObjects
public import CertiLean.Contract.Rows.Inline.ScalarArrays
public import CertiLean.Source.Claim.FreshCall

meta import CertiLean.Contract.Rows.Inline.NewObjects

/-!
# Reserving space for byte and double arrays

Each wrapper in Lean 4.37 checks the tag and delegates to `lean_alloc_sarray`.
One proof follows both Clight bodies, including the checked multiplication and
addition. Only the allocation primitive lies outside the header.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ByteWriteOp FreshCall ScalarKind)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open ObjectBody (Made defined allocScalars emptyWith)

local notation "cName" => LP64ClightContext.sourceIdentifier

namespace ScalarArray

/-- The first argument to `lean_alloc_sarray`, before conversion to an unsigned int. -/
def elementSize : ScalarKind → Clight.Expr
  | .byte => .constInt 1 ScalarClight.signedIntType
  | .float => .sizeOf ScalarClight.float64Type ObjectBody.size

/-- The two wrappers in lean.h, with the allocator and all reached helpers. -/
def reserve (kind : ScalarKind) : Code where
  symbol := match kind with
    | .byte => ByteWriteOp.empty.symbol
    | .float => FreshCall.floatArray.symbol
  function := emptyWith "lean_alloc_sarray" allocScalars [elementSize kind]
  callees := Inline.isScalar :: unbox :: defined "lean_alloc_sarray" allocScalars ::
    headerFunctions ++ allocating
  contracts := [Contract.allocObjectEntry]
  fields := Made.scalars.fields
  sizes := [(cName Made.scalars.struct, 24)]
  dropped := [false]

/-- The caller passes the width and zero live elements. The unboxed capacity
is the last argument. Both checks in the allocator follow from the source bound. -/
theorem reserve_returns {kind : ScalarKind} {program : CheckedProgram}
    {runtime : Runtime.Interface} {ghost : MpzGhost}
    (within : (reserve kind).In program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf (reserve kind).contracts runtime ghost)
    {c : Nat} (small : c < kind.capacityLimit) (m : Memory.State) :
    Returned program runtime (reserve kind).function [.long (taggedWord c)] m
      (New (24 + kind.width * c)
        (headerWord (sizeFieldCarrier 0) Made.scalars.tag (UInt32.ofNat kind.width))
        (.long 0) (.long (UInt64.ofNat c)) m) := by
  obtain ⟨tagged, fits⟩ := ScalarKind.capacity_fits small
  have safe : 24 + kind.width * c < 2 ^ 64 := by
    cases kind
    · change 24 + c < 2 ^ 64 at fits
      change 24 + 1 * c < 2 ^ 64
      rwa [Nat.one_mul]
    · exact fits
  refine emptyWith_returned (name := "lean_alloc_sarray") (function := allocScalars)
    (width := [elementSize kind]) (arguments := [.int (UInt32.ofNat kind.width),
      .long 0, .long (UInt64.ofNat c)]) within.nodup (within.callee (.head _)) layer
    (within.callee (.tail _ (.head _))) (within.callee (.tail _ (.tail _ (.head _))))
    (by decide +kernel) tagged ?_ ?_
  · intro _ _ _ read
    cases kind
    · exact .cons (.int 1 _) (fun _ => rfl) <| .cons (.int 0 _) (fun _ => rfl) <|
        .cons (.temporary read) (fun _ => rfl) .nil
    · exact .cons (u := .long 8) (fun _ _ => rfl) (fun _ => rfl) <|
        .cons (.int 0 _) (fun _ => rfl) <| .cons (.temporary read) (fun _ => rfl) .nil
  · intro memory
    exact allocScalars_returned (n := 0)
      (Made.ready_of_in within (fun _ h => .tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))
        (fun _ h => h))
      (fun _ h => within.callee (.tail _ (.tail _ (.tail _ (List.mem_append_right _ h)))))
      contracts (within.sizes _ (.head _)) (by cases kind <;> decide)
      (Nat.lt_trans tagged (by decide)) safe

/-- The fresh block can lie beyond the caller's next block since Clight allocates
function locals. Extend the source allocation at the block actually returned. -/
theorem reserve_refines (kind : ScalarKind) :
    Refines kind.Reserve (Scalars kind) (reserve kind) := by
  constructor
  · intro program within ids runtime ghost entry route data contracts vs s t r step
    obtain ⟨c, small, rfl, rfl, rfl⟩ := step
    intro reserved w m args caller locals temps continuation temp relation held valid related _
    change w.ArgumentsRelation [.tagged c] args at related
    cases related with
    | cons head rest =>
      cases rest
      obtain ⟨_, rfl⟩ := head.bound_of_tagged
      obtain ⟨_, out, kept, ⟨block, rfl, fresh, cell⟩, run⟩ :=
        reserve_returns within data.isScalar contracts small m
      have object : (kind.empty c).Valid RuntimeLimits.lean64 := by
        cases kind <;> exact ⟨Nat.zero_lt_succ _, rfl, .inl rfl, by decide, Nat.zero_le _, rfl⟩
      obtain ⟨later, ext, _, atBlock, rel, pointer⟩ :=
        relation.allocateFresh kept (Nat.le_of_not_lt fresh) cell.room.valid
          (fun h => fresh (valid _ h)) (kind.empty c) object (fun _ _ _ eq => by cases eq)
      obtain ⟨traces, steps⟩ := run caller temp locals temps continuation
      refine ⟨_, out, later, traces, steps, ext, kept.preservesReservedBlocks valid, rel,
        PayloadTie.allocate (ScalarArrayCall.held_agrees kind) held relation kept ext ?_,
        pointer, trivial⟩
      rw [atBlock]
      intro n capacity bytes eq
      cases eq
      cases kind <;> exact ⟨block, rfl, by decide, cell.first, by simp [ScalarKind.elements]⟩
  · intro contract member
    obtain rfl := List.mem_singleton.mp member
    cases kind <;> decide +kernel
  · exact Sample.covers (by cases kind <;> decide +kernel) (by cases kind <;> decide +kernel)
      (Sample.held kind)
      ⟨[.tagged 0], _, _, ⟨0, by cases kind <;> decide, rfl, rfl, rfl⟩, by cases kind <;> passes⟩

/-- The byte wrapper calls the allocator with width 1. -/
@[inline_row ByteArray.emptyWithCapacity]
theorem byteReserve_refines :
    Refines (ByteWriteOp.table.Step .empty) (Scalars .byte) (reserve .byte) :=
  reserve_refines .byte

/-- The double wrapper uses the LP64 size of a double, including at zero capacity. -/
@[inline_row FloatArray.emptyWithCapacity]
theorem floatReserve_refines :
    Refines (FreshCall.table.Step .floatArray) (Scalars .float) (reserve .float) :=
  reserve_refines .float

end ScalarArray
end CertiLean.Tactic.Header.Inline
