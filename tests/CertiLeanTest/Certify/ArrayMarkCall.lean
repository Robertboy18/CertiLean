/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Array.MarkCalls
import CertiLean.Tactic.Certify.ReadyReleases

/-! # Array marks across counted calls -/

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Model (ArrayMarkOp arrayObject)
open CertiLean.Tactic.Header.Inline
open CertiLean.Tactic.Certify
open CertiLean.Runtime.Header.Inline
open CertiLean.Runtime (Heap State)

namespace CertiLeanTest.Certify.ArrayMarkCall

private def switches : RouteNeeds where
  drops := true
  closures := true
  tags := true
  scalars := true
  arrays := true
  bytes := true
  writes := true

/-- The counted call is inhabited. With reads, writes and releases on, a marked abstract array
can be related to an ordinary C array. On two aliases of that block the inline
body returns the same pointer and the counted tie holds afterward. -/
example (ids : ProjectionHeaderClight.Identifiers) (runtime : Runtime.Interface) :
    let first := BlockAllocation.entry Memory.empty.nextBlock
    let ghost := (MpzGhost.withMalloc first Heap.empty).headed
    let s := (State.empty.allocate (arrayObject 0 []).withMark).1
    let a := State.empty.next
    let good := RouteTie switches (fun _ => .int 0) False ghost first
    let f := Linear.propagateMark .array
    ∃ alloc m program,
      TieReady ids good alloc s m ∧
      ArrayMarkOp.Step .propagate [.tagged 0, .tagged 0, .heap a, .heap a] s s (.heap a) ∧
      Linear.propagateMarkCalls .array [.tagged 0, .tagged 0, .heap a, .heap a] s s (.heap a) ∧
      f.In program ∧
      let p := Value.pointer (alloc.embedding a) Offset.zero
      Contract.ArrayMark.Call [p, p] m p m ∧
      Updates program runtime m f.function [p, p] m p := by
  intro first ghost s a good f
  have framed := MpzGhost.withMalloc_framed first Heap.empty
  have empty := RouteTie.ready_empty (projectionIds := ids) (need := switches)
    (code := fun _ => .int 0) (strings := False) (ghost := ghost) (digits := first.digits) Memory.empty
  have fits : CertiLean.Source.Claim.arrayDataOffset + 8 * ([] : List Value).length <
      UInt64.size := by decide
  obtain ⟨_, m, alloc, pushes, _, valid, fields, exclusive, writable⟩ :=
    Contract.arrayLiteral_exists Memory.empty [] fits (by simp)
  have preserved := pushes.preservesExistingBlocks (by simp [Memory.State.validBlock])
    (Contract.arrayAllocationMemory_preservesExistingBlocks alloc)
  have ok := (Linear.valid_withMark (kind := .array)
    (CertiLean.Source.Model.ArrayOp.arrayObject_valid (capacity := 0) (elements := [])
      (by decide) (by simp [CertiLean.Runtime.allObjectValues])) trivial).2
  obtain ⟨world, -, ready⟩ := empty.allocate (RouteTie.keepsAllocationWith framed.headed true)
    preserved (Nat.le_refl _) valid ok (by nofun) (rc := 1) exclusive
    (show CertiLean.Runtime.RefCount.Encodes (.singleThreaded 1) 1 from ⟨by decide, by decide⟩)
    (by rw [pushes.validAccess]; exact Contract.arrayAllocationMemory_countWritable alloc)
    (fun _ _ => .singleThreadedArray (elements := []) (targets := []) rfl rfl rfl
      (pushes.specialHeader.mpr (.arrayAllocation fits alloc)) fields (fun _ h => by cases h)
      writable .nil)
  have held : ArrayMarkOp.ArrayAt s a :=
    ⟨_, 0, 0, [], State.empty.allocate_lookup _, rfl⟩
  have step : ArrayMarkOp.Step .propagate [.tagged 0, .tagged 0, .heap a, .heap a] s s (.heap a) :=
    ⟨_, _, _, _, rfl, held, held, rfl, rfl⟩
  have ptr : world.ValueRelation (.heap a) (.pointer (world.embedding a) Offset.zero) :=
    EmbeddedValueRelation.heap_iff.mpr ⟨ready.1.sourceNext_eq ▸ Nat.lt_succ_self a, rfl⟩
  obtain ⟨_, _, _, call, _⟩ :=
    ArrayMarkCall.refines (need := switches) rfl step ready.1 ready.2 (fun _ h => h.elim)
      (.cons ptr (.cons ptr .nil))
  obtain ⟨program, _, _, _, _, _, _, _, _, _, _, _, within, _⟩ :=
    (Linear.propagateMark_refines .array).covered
  obtain ⟨_, _, eq, src, dst, -, -⟩ := call
  cases eq
  have ret := Contract.ArrayMark.returns src dst
  exact ⟨world, m, program, ready, step, ArrayMarkCall.within .propagate
    ready.1.sourceWellFormed step, within, ret, Contract.ArrayMark.runs within ret⟩

/-- A marked source cannot satisfy the clear contract. -/
example {m : Memory.State} {b : Block} {word : UInt32}
    (loaded : m.load .int32 b 4 = some (.int word))
    (marked : ObjectBody.otherByte word = 128) {v result after} :
    ¬ Contract.ArrayMark.Call [.pointer b Offset.zero, v] m result after := by
  rintro ⟨_, _, same, ⟨-, _, _, ⟨c, load⟩, -⟩, -⟩
  cases same
  cases Option.some.inj (loaded.symm.trans load)
  have clear : ObjectBody.otherByte
      (setHeaderTagOther c CertiLean.LeanHeader.constants.arrayTag 0) = 0 :=
    extractBitfield_otherByte_setHeaderTagOther _ _ _ (by decide)
  exact (by decide : (128 : UInt32) ≠ 0) (marked.symm.trans clear)

end CertiLeanTest.Certify.ArrayMarkCall
