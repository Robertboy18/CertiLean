/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import CertiLean.Contract.Rows.Inline.UpdateBodies

public import CertiLean.Contract.IntOfNat
public import CertiLean.Contract.Rows.Inline.NewObjects
public import CertiLean.Contract.Rows.Inline.Objects
public import CertiLean.Source.Claim.RefCall
public import CertiLean.Tactic.Certify.Array.TieKeeps

meta import CertiLean.Contract.Rows.Inline.NewObjects

/-!
# Empty arrays and forced thunks

The Clight bodies in `NewObjects` allocate a fresh block beyond the caller's heap.
Extend the source allocation at that block and check the object fields needed by
the array and thunk operations. The wrapper bodies call the allocation primitives.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.Runtime.Header.Inline
open CertiLean.Source.Model (ArrayOp CellKind RefOp)
open CertiLean.Tactic.Certify
open ObjectBody (Made defined allocArray emptyWith thunkPure align allocSmall)

local notation "cName" => LP64ClightContext.sourceIdentifier

/-! ## Empty arrays -/

/-- Both array constructors call the same wrapper with a tagged capacity. -/
def reserveArray : Code where
  symbol := ArrayOp.mkEmpty.symbol
  function := emptyWith "lean_alloc_array" allocArray []
  callees := Inline.isScalar :: unbox :: defined "lean_alloc_array" allocArray ::
    headerFunctions ++ allocating
  contracts := [Contract.allocObjectEntry]
  fields := Made.array.fields
  sizes := [(cName Made.array.struct, 24)]
  dropped := [true, false]

/-- The wrapper passes size zero and the unboxed capacity to the allocator. -/
theorem reserveArray_returns {program : CheckedProgram}
    {runtime : Runtime.Interface} {ghost : MpzGhost}
    (within : reserveArray.In program) (layer : IsScalarRuntimeLayer.Includes runtime)
    (contracts : ContractLayer.IncludesOf reserveArray.contracts runtime ghost)
    {c : Nat} (small : c < Source.Model.bound) (fits : Source.Model.CapacityFits c)
    (m : Memory.State) :
    Returned program runtime reserveArray.function [.long (taggedWord c)] m
      (New (24 + 8 * c) (headerWord (sizeFieldCarrier 0) Made.array.tag 0)
        (.long 0) (.long (UInt64.ofNat c)) m) := by
  refine emptyWith_returned (name := "lean_alloc_array") (function := allocArray)
    (width := []) (arguments := [.long 0, .long (UInt64.ofNat c)])
    within.nodup (within.callee (.head _)) layer (within.callee (.tail _ (.head _)))
    (within.callee (.tail _ (.tail _ (.head _)))) (by decide +kernel) small ?_ ?_
  · intro _ _ _ read
    exact .cons (.int 0 _) (fun _ => rfl) <| .cons (.temporary read) (fun _ => rfl) .nil
  · intro memory
    exact allocArray_returned (n := 0)
      (Made.ready_of_in within (fun _ h => .tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))
        (fun _ h => h))
      (fun _ h => within.callee (.tail _ (.tail _ (.tail _ (List.mem_append_right _ h)))))
      contracts (within.sizes _ (.head _)) fits

/-- All the reserved slots are writable, and there is no element to read yet. -/
private theorem freshArray {c : Nat} {m : Memory.State} {b : Block} {w : BlockAllocation}
    (fits : Source.Model.CapacityFits c)
    (cell : Contract.Cell m b (24 + 8 * c) (headerWord (sizeFieldCarrier 0) Made.array.tag 0)
      (.long 0) (.long (UInt64.ofNat c))) :
    ArrayCall.GatedCountedTie.Fresh True True True w (Source.Model.arrayObject c []) m b := by
  refine ⟨⟨?_, fun _ => ⟨?_, fun _ => ?_⟩⟩, fun _ =>
    CountsReady.Fresh.one rfl cell.count
      (cell.room.writable _ 0 (by simp [Memory.chunkSize]; omega) rfl)⟩
  · rintro _ _ _ ⟨⟩
    refine ⟨[], ⟨⟨⟨0, cell.word⟩, cell.first, cell.second, Nat.zero_le _, fits⟩, rfl,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ => ⟨?_, ?_⟩, fun _ => cell.count⟩,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · exact cell.room.writable _ 8 (by simp [Memory.chunkSize]; omega) rfl
    · intro i lt
      exact cell.room.writable _ (24 + 8 * i) (by change 24 + 8 * i + 8 ≤ _; omega)
        (by change decide (((24 + 8 * i : Nat) : Int) % 8 = 0) = true; simp)
  · rintro _ _ _ _ ⟨⟩
  · rintro _ _ ⟨⟩

/-- The source allocates the array at its next address. The new allocation maps
that address to the fresh block returned by the Clight body. -/
@[inline_row Array.emptyWithCapacity]
theorem emptyWithCapacity_refines :
    Refines (ArrayOp.table.Step .emptyWithCapacity) Objects reserveArray := by
  constructor
  · intro program within ids runtime ghost entry route data contracts vs s t r step
    obtain ⟨_, c, rfl, fits, h⟩ := step
    cases h
    intro reserved w m args caller locals temps continuation temp relation held valid related _
    change w.ArgumentsRelation [.tagged c] args at related
    cases related with
    | cons head rest =>
      cases rest
      obtain ⟨small, rfl⟩ := head.bound_of_tagged
      obtain ⟨_, out, kept, ⟨block, rfl, fresh, cell⟩, run⟩ :=
        reserveArray_returns within data.isScalar contracts small fits m
      have object : (Source.Model.arrayObject c []).Valid RuntimeLimits.lean64 := by
        exact ArrayOp.arrayObject_valid (Nat.zero_le _)
          (by simp [CertiLean.Runtime.allObjectValues])
      obtain ⟨later, ext, _, atBlock, rel, pointer⟩ :=
        relation.allocateFresh kept (Nat.le_of_not_lt fresh) cell.room.valid
          (fun h => fresh (valid _ h)) _ object (fun _ _ _ eq => by cases eq)
      obtain ⟨traces, steps⟩ := run caller temp locals temps continuation
      refine ⟨_, out, later, traces, steps, ext, kept.preservesReservedBlocks valid, rel,
        ArrayCall.GatedCountedTie.keepsAllocation True True True relation rfl ext
          kept.frontierMonotone (fun _ _ lookup => kept.agrees _ (relation.heapBlockValid lookup))
          ?_ held, pointer, trivial⟩
      rw [relation.sourceNext_eq, atBlock]
      exact freshArray fits cell
  · intro contract member
    obtain rfl := List.mem_singleton.mp member
    decide +kernel
  · exact Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .tagged 0], _, _,
        ⟨_, 0, rfl, by unfold Source.Model.CapacityFits; decide, rfl⟩, by passes⟩

/-- The legacy array constructor has the same C symbol and source step. -/
@[inline_row Array.mkEmpty]
theorem mkEmpty_refines : Refines (ArrayOp.table.Step .mkEmpty) Objects reserveArray :=
  emptyWithCapacity_refines

/-! ## Forced thunks -/

/-- The allocation and header functions reached by `lean_thunk_pure`. -/
def pureThunk : Code where
  symbol := RefOp.symbol (.make .forced)
  function := thunkPure
  callees := defined "lean_align" align :: coldFunction Contract.allocSmallObjectEntry ::
    defined "lean_alloc_small_object" allocSmall :: headerFunctions
  contracts := [Contract.allocSmallObjectEntry]
  fields := Made.thunk.fields
  sizes := [(cName Made.thunk.struct, 24)]
  dropped := [true, false]

/-- The returned thunk has one owner. Its value field contains the argument,
which stays represented when the allocation acquires the new block. -/
@[inline_row Thunk.pure]
theorem pureThunk_refines :
    Refines (RefOp.table.Step (.make .forced)) Objects pureThunk := by
  constructor
  · intro program within ids runtime ghost entry route data contracts vs s t r step
    obtain ⟨v, ⟨_, rfl⟩, object, h⟩ := step
    cases h
    intro reserved w m args caller locals temps continuation temp relation held valid related _
    change w.ArgumentsRelation [v] args at related
    cases related with
    | cons head rest =>
      cases rest
      obtain ⟨_, out, kept, ⟨block, rfl, fresh, cell⟩, run⟩ :=
        thunkPure_returned (memory := m)
          (Made.ready_of_in within (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h))
          (within.callee (.head _)) (within.callee (.tail _ (.head _)))
          (within.callee (.tail _ (.tail _ (.head _)))) contracts (within.sizes _ (.head _))
          (head.1.canonicalFor_objectPointer object _ _)
      obtain ⟨later, ext, _, atBlock, rel, pointer⟩ :=
        relation.allocateFresh kept (Nat.le_of_not_lt fresh) cell.room.valid
          (fun h => fresh (valid _ h)) _ (CellKind.valid .forced object)
          (fun _ _ _ eq => by cases eq)
      obtain ⟨traces, steps⟩ := run caller temp locals temps continuation
      refine ⟨_, out, later, traces, steps, ext, kept.preservesReservedBlocks valid, rel,
        ArrayCall.GatedCountedTie.keepsAllocation True True True relation rfl ext
          kept.frontierMonotone (fun _ _ lookup => kept.agrees _ (relation.heapBlockValid lookup))
          ?_ held, pointer, trivial⟩
      rw [relation.sourceNext_eq, atBlock]
      refine ⟨⟨?_, fun _ => ⟨?_, fun _ => ?_⟩⟩, fun _ =>
        CountsReady.Fresh.one rfl cell.count (cell.room.writable _ 0 (by decide) rfl)⟩
      · rintro _ _ _ ⟨⟩
      · rintro _ _ _ _ ⟨⟩
      · rintro _ _ ⟨⟩
        exact ⟨_, cell.first, BlockAllocation.ValueRelation.transport ext head⟩
  · intro contract member
    obtain rfl := List.mem_singleton.mp member
    decide +kernel
  · exact Sample.covers (by decide +kernel) (by decide +kernel) Sample.tied
      ⟨[.tagged 0, .tagged 0], _, _,
        RefOp.make_step .forced ⟨_, rfl⟩ (show (CertiLean.Runtime.Value.tagged 0).IsObject from
          trivial) _, by passes⟩

end CertiLean.Tactic.Header.Inline
