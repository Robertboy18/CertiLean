/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Rows.Inline.Utf8Option.Body

/-!
# Execution of the allocating branch of optional lookup
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Option

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.CompCert.V318.Clight (Expr CType Statement defaultCallingConvention)
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open Utf8Position Utf8Get
open ObjectBody (object size t1 t2 t3)

local notation "cName" => LP64ClightContext.sourceIdentifier

variable {p : CheckedProgram} {rt : Runtime.Interface} {ids : ProjectionHeaderClight.Identifiers}
    {m body now : Memory.State} {v : Reader} {t : TempEnvironment (clightModel p rt)}
    {l : LocalEnvironment (clightModel p rt)} {c : Char}

theorem tagged (c : Char) : c.val.toNat < Source.Model.bound :=
  Nat.lt_trans c.val.toNat_lt (by decide)

theorem boxed (read : t t2 = some (.int c.val)) :
    HasValue p rt m v t (NatWord.boxed (.cast (temp t2) size))
      (.long (taggedWord c.val.toNat)) := by
  refine boxed_value rfl (tagged c) (.cast (.temporary read) ?_)
  intro _
  have eq : UInt64.ofNat c.val.toNat = c.val.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (tagged c) (by decide)), UInt32.toNat_toUInt64]
  rw [eq]
  rfl

theorem store_run (within : code.In p) (layer : ConstructorRuntimeLayer.Includes rt p ids)
    (entered : m.PreservesExistingBlocks body) (kept : body.PreservesExistingBlocks now)
    (read : t t2 = some (.int c.val)) :
    BodyRuns p rt code.function l (fun block => body.nextBlock.toNat ≤ block.toNat)
      (fun exit value => ∀ final, Leaves m body exit final → answer ids m (some c) final value)
      true makeSome [] now v t := by
  obtain ⟨alloc, got⟩ := ConstructorAllocationMemory.exists_transition now 1 1 0 0
  obtain ⟨stored, wrote⟩ := InitializationTerminalExecution.exists_mkOkSetterAssignment
    p.composites ids (.long (taggedWord c.val.toNat)) (got.objectFieldWritable 0 (by decide))
  have fresh : ¬ body.validBlock now.nextBlock := Nat.not_lt_of_ge kept.frontierMonotone
  refine .sequence <| .external (v := .pointer now.nextBlock Offset.zero) (trace := rt.emptyTrace)
    (vs := [.int 1, .int 1, .int 0]) (after := alloc)
    (externalFunction := ConstructorAllocation.external LP64ClightContext.context)
    ⟨within.nodup, within.callee (.tail _ (.tail _ (.head _))),
      show cName "lean_alloc_ctor" ∉ [cName "s", cName "i0"] by decide +kernel⟩ rfl
    (got.preservesExistingBlocks.outside _)
    (layer.call (.allocation (by decide) (by decide) (by decide) rfl rfl rfl rfl got)) <| .next ?_
  have read' : (setOptionalTemp (model := clightModel p rt) (some t3) (Value.pointer now.nextBlock Offset.zero) t) t2 =
      some (.int c.val) := by
    simpa only [setOptionalTemp, TempEnvironment.set, show t2 ≠ t3 by decide +kernel,
      ↓reduceIte] using read
  refine .sequence <| .external (v := .undefined) (trace := rt.emptyTrace)
    (vs := [.pointer now.nextBlock Offset.zero, .int 0, .long (taggedWord c.val.toNat)])
    (after := stored) (externalFunction := ObjectSet.setterExternal LP64ClightContext.context)
    ⟨within.nodup, within.callee (.tail _ (.tail _ (.tail _ (.head _)))),
      show cName "lean_ctor_set" ∉ [cName "s", cName "i0"] by decide +kernel⟩ ?_
    ((Memory.State.PreservesBlocksOutside.refl _ _).assignLocation
      (.inr kept.frontierMonotone) wrote)
    (layer.call (.setter (index := 0) (by decide) rfl rfl rfl rfl wrote)) <| .next ?_
  · have sent : HasValues p rt alloc v
        (setOptionalTemp (model := clightModel p rt) (some t3) (Value.pointer now.nextBlock Offset.zero) t)
        [.tempVariable t3 object, .constInt 0 uint32Type, NatWord.boxed (.cast (temp t2) size)]
        [object, uint32Type, object]
        [.pointer now.nextBlock Offset.zero, .int 0, .long (taggedWord c.val.toNat)] :=
      .cons (.temporary temporary_self) (fun _ => rfl)
        (.cons (.int _ _) (fun _ => rfl) (.cons (boxed read') (fun _ => rfl) .nil))
    exact sent alloc (.refl _)
  refine .return (value?_set _ _ _) rfl fun final leaves =>
    ⟨now.nextBlock, rfl, fun live => fresh (entered.validBlock live), ?_, ?_⟩
  · rw [Memory.State.validBlock, leaves.frontier, Memory.nextBlock_assignLocation wrote]
    exact got.validBlock
  · intro w
    exact (singleton (by decide) (tagged c) got wrote w).ofAgreesAt
      leaves.frontier (leaves.agrees _ (.inr fresh))

end CertiLean.Tactic.Header.Inline.Utf8Option
