/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Replay
import CertiLean.Simulation.Concrete.Data.GeneratedClosures
import CertiLean.EndToEnd.Runtime.ReleaseFunctional
import CertiLean.CompCert.V318.Concrete.Link

/-!
# Checked runtime calls for Clight replay

These handlers construct calls in the existing dispatcher. Its functionality theorems
exclude any other result and memory for the same external, arguments and initial memory.
-/

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

local notation "ctx" => LP64ClightContext.context

private theorem dispatched {p : CheckedProgram} {ef : Clight.ExternalFunction}
    {vs : List Value} {m : Memory.State} {out : Value × Memory.State}
    (allowed : GeneratedRuntime.Payload ef ∨ ReleaseExternal ef)
    (call : (dispatcher p).externalCall ef vs m () out.1 out.2) :
    Effect (dispatcher p) ef vs m out :=
  ⟨⟨(), call⟩, fun other =>
    (externalsFunctional_dispatcher_payloadRelease p p allowed other call).2⟩

private def alloc (m : Memory.State) (tag fields size : Nat) :
    Option { m' // ConstructorAllocationMemory m m' tag fields 0 size } := do
  let ⟨rc, hrc⟩ ← ((constructorBlockMemory m (constructorAllocationBytes fields 0 size)).bind
    fun mem => mem.store .int32 m.nextBlock 0 (.int Word32.one)).attach
  let ⟨.int carrier, hload⟩ ← (rc.load .int32 m.nextBlock 4).attach | none
  let ⟨m', hstore⟩ ← (rc.store .int32 m.nextBlock 4
    (.int (setHeaderTagOther carrier tag fields))).attach
  return ⟨m', rc, hrc, carrier, hload, hstore⟩

def free (m : Memory.State) (b : Block) :
    Option { m' // ConstructorFree m b m' } := do
  let ⟨tag, read⟩ ← (headerField? m b 24 8).attach
  if fit : tag ≤ RuntimeLimits.lean64.maxCtorTag then
    let ⟨m', hfree⟩ ← (m.mallocFree b).attach
    return ⟨m', .intro (headerField?_sound read) fit hfree⟩
  else none

def release (fuel : Nat) (m : Memory.State) (b : Block) :
    Option { m' // DecRefRuntimeLayer.Release m b m' } := do
  let ⟨rc, read⟩ ← (countAt? m b).attach
  if above : 1 < rc then
    let ⟨m', store⟩ ← (m.store .int32 b 0 (.int (rc - 1).toUInt32)).attach
    return ⟨m', .decrement_of_lt (countAt?_sound read) above store⟩
  else if zero : rc = 0 then
    return ⟨m, .persistent (countAt?_sound (zero ▸ read))⟩
  else if mpz : rc = 1 ∧ headerField? m b 24 8 =
      some (CertiLean.Runtime.SpecialTag.encode .mpz) then
    let ⟨m', freed⟩ ← (m.mallocFree b).attach
    have count := countAt?_sound read
    return ⟨m', by
      obtain ⟨rfl, tag⟩ := mpz
      exact .cold count above zero (.released count (by decide)
        (.mpz (.intro (headerField?_sound tag) freed) .done))⟩
  else
    let ⟨(m', _), cold⟩ ← (coldRelease? fuel m b).attach
    return ⟨m', .cold (countAt?_sound read) above zero (coldRelease?_sound cold)⟩

/-- The field loop of `lean_dec_ref_known`, parameterized by the release relation for
an object field. This lets literal models add leaf releases while keeping the dispatcher's
order, field reads, and handling of tagged words. -/
abbrev Drop := Memory.State → Block → Memory.State → Prop

inductive Fields (drop : Drop) (b : Block) : Nat → Nat → Memory.State → Memory.State → Prop
  | done : Fields drop b i 0 m m
  | scalar {m : Memory.State} {word : UInt64}
      (read : m.load .int64 b (Int.ofNat (8 + 8*i)) = some (.long word))
      (odd : word % 2 = 1)
      (rest : Fields drop b (i+1) n m m') : Fields drop b i (n+1) m m'
  | heap {m : Memory.State} (read : m.load .int64 b (Int.ofNat (8 + 8*i)) = some (.pointer child Offset.zero))
      (dec : drop m child mid)
      (rest : Fields drop b (i+1) n mid m') : Fields drop b i (n+1) m m'

theorem Fields.known {b i n m m'} (h : Fields DecRefRuntimeLayer.Release b i n m m') :
    KnownDrops b i n m m' := by
  induction h with
  | done => exact .done
  | scalar read odd _ ih => exact .scalar read odd ih
  | heap read dec _ ih => exact .heap read dec ih

theorem Fields.unique {drop : Drop}
    (det : ∀ {m b m' m''}, drop m b m' → drop m b m'' → m' = m'')
    {b i n m m' m''} (h : Fields drop b i n m m') (h' : Fields drop b i n m m'') :
    m' = m'' := by
  induction h generalizing m'' with
  | done => cases h'; rfl
  | scalar read _ _ ih =>
    cases h' with
    | scalar _ _ rest => exact ih rest
    | heap read' _ _ => cases read.symm.trans read'
  | heap read dec _ ih =>
    cases h' with
    | scalar read' _ _ => cases read.symm.trans read'
    | heap read' dec' rest =>
      cases (Value.pointer.inj (Option.some.inj (read.symm.trans read'))).1
      cases det dec dec'
      exact ih rest

def drops {drop : Drop} (step : ∀ m b, Option {m' // drop m b m'})
    (b : Block) (i : Nat) (m : Memory.State) :
    (n : Nat) → Option { m' // Fields drop b i n m m' }
  | 0 => some ⟨m, .done⟩
  | n + 1 => do
    let v ← (m.load .int64 b (Int.ofNat (8 + 8 * i))).attach
    match v with
    | ⟨.long word, read⟩ =>
      if odd : word % 2 = 1 then
        let ⟨m', rest⟩ ← drops step b (i + 1) m n
        return ⟨m', .scalar read odd rest⟩
      else none
    | ⟨.pointer child o, read⟩ =>
      if z : o = Offset.zero then
        let ⟨middle, dec⟩ ← step m child
        let ⟨m', rest⟩ ← drops step b (i + 1) middle n
        return ⟨m', .heap (z ▸ read) dec rest⟩
      else none
    | _ => none

private theorem closureEffect {p : CheckedProgram} {ef : Clight.ExternalFunction}
    {vs : List Value} {m : Memory.State} {out : Value × Memory.State}
    (allowed : GeneratedRuntime.ClosurePayload ef)
    (call : ClosureRuntimeLayer.Call Runtime.Interface.empty ef vs m () out.1 out.2) :
    Effect (dispatcher p) ef vs m out := by
  have ctxCall : (dispatcher p).externalCall ef vs m () out.1 out.2 :=
    externalCall_dispatcher_iff.mpr (.inl call)
  exact ⟨⟨_, ctxCall⟩, fun other =>
    (externalsFunctional_dispatcher_closures p p (.inr allowed) other ctxCall).2⟩

private def closure (p : CheckedProgram) (ef : Clight.ExternalFunction) (b : Block)
    (o : Offset) (i : UInt32) (v : Value) (m : Memory.State) :
    Option { out : Value × Memory.State //
      Effect (dispatcher p) ef [.pointer b o, .int i, v] m out } := do
  if ext : ef = ClosureRuntimeLayer.allocationExternal ctx then
    match hv : v with
    | .int n =>
      if fit : 0 < i.toNat ∧ n.toNat < i.toNat then
        let ⟨m', alloc⟩ ← (closureAllocationMemory m (.pointer b o) i.toNat n.toNat).attach
        return ⟨(.pointer m.nextBlock Offset.zero, m'), closureEffect (.inl ext)
          (.allocation fit.1 fit.2 i.toNat_lt ext (by simp [hv, constructorNaturalValue]) rfl rfl alloc)⟩
      else none
    | _ => none
  else if ext : ef = ClosureRuntimeLayer.setterExternal ctx then
    let ⟨.int carrier, read⟩ ← (m.load .int32 b 4).attach | none
    let ⟨.int n, fixed⟩ ← (m.load .int16Unsigned b 18).attach | none
    if fit : o = Offset.zero ∧ i.toNat < n.toNat ∧ n.toNat < 2^16 ∧
        Memory.extractBitfield .i32 .unsigned 24 8 carrier = UInt32.ofNat closureTag ∧
        Value.int n = halfwordValue n.toNat then
      let ⟨m', write⟩ ← (m.store .int64 b (closureArgumentOffset i.toNat) v).attach
      return ⟨(.undefined, m'), closureEffect (.inr ext)
        (.setter fit.2.1 fit.2.2.1 ext (by simp [fit.1, constructorNaturalValue]) rfl rfl read
          fit.2.2.2.1 (by rw [fixed, fit.2.2.2.2]) write)⟩
    else none
  else none

/-- Check the exact external signature and memory transition at each call. The fuel also
bounds the worklist of the reference-count deletion loop. -/
def heap (p : CheckedProgram) (fuel : Nat) : Handler (dispatcher p)
  | ef, [.int tag, .int fields, .int size], m => do
    if ext : ef = ConstructorAllocation.external ctx then
      if fit : tag.toNat ≤ RuntimeLimits.lean64.maxCtorTag ∧
          fields.toNat < RuntimeLimits.lean64.maxCtorFields ∧
          constructorScalarBytes 0 size.toNat < RuntimeLimits.lean64.maxCtorScalarBytes then
        let ⟨m', h⟩ ← alloc m tag.toNat fields.toNat size.toNat
        return ⟨(.pointer m.nextBlock Offset.zero, m'),
          dispatched (.inl (.inr (.inl ext))) (externalCall_dispatcher_iff.mpr
            (.inr (.inl (.allocation fit.1 fit.2.1 fit.2.2 ext (by
              simp [constructorScalarSizeValue, constructorScalarBytes, constructorNaturalValue])
              rfl rfl h))))⟩
      else none
    else none
  | ef, [.pointer b o, .int i, v], m => do
    if ext : ef = ObjectSet.setterExternal ctx then
      if z : o = Offset.zero then
        let ⟨m', h⟩ ← (Memory.assignLocation p.composites dispatcherIds.objectPointerType m b
          (Layout.constructorObjectFieldOffset i.toNat) .full v).attach
        return ⟨(.undefined, m'), dispatched (.inl (.inr (.inr (.inl ext))))
          (externalCall_dispatcher_iff.mpr (.inr (.inl (.setter i.toNat_lt ext
            (by simp [z, constructorNaturalValue]) rfl rfl h))))⟩
      else none
    else closure p ef b o i v m
  | ef, [.pointer b o, .int n], m => do
    if ext : ef = knownExternal ctx then
      if z : o = Offset.zero then
        let ⟨rc, read⟩ ← (countAt? m b).attach
        if one : rc = 1 then
          let ⟨middle, hd⟩ ← drops (release fuel) b 0 m n.toNat
          let ⟨m', hf⟩ ← free middle b
          return ⟨(.undefined, m'), dispatched (.inr (.inr (.inr ext))) (by
            subst ef o rc
            exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
              (.heapDecKnownExclusive (countAt?_sound read) hd.known hf)))))))⟩
        else
          let ⟨m', h⟩ ← release fuel m b
          return ⟨(.undefined, m'), dispatched (.inr (.inr (.inr ext))) (by
            subst ef o
            exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
              (.heapDecKnownShared (countAt?_sound read) one h)))))))⟩
      else none
    else none
  | ef, [.pointer b o], m => do
    if ext : ef = AdaptedHeader.isScalar then
      if even : o % 2 = 0 then
        return ⟨(.int 0, m), dispatched (.inl (.inr (.inr (.inr (.inl ext))))) (by
          subst ef
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inl (.heap even))))))⟩
      else none
    else if ext : ef = unaryExternal ctx "lean_inc" ∨ ef = unaryExternal ctx "lean_inc_ref" then
      if z : o = Offset.zero then
        let ⟨rc, read⟩ ← (countAt? m b).attach
        let count := CertiLean.Runtime.RcModel.incRefN rc 1
        let ⟨m', store⟩ ← (m.store .int32 b 0 (.int count.toUInt32)).attach
        return ⟨(.undefined, m'), dispatched (.inl (.inl (ext.imp_right Or.inl))) (by
          subst o
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.heapInc ext ⟨rc, countAt?_sound read, .inl store⟩)))))))⟩
      else none
    else if ext : ef = unaryExternal ctx "lean_del_object" then
      if z : o = Offset.zero then
        let ⟨m', h⟩ ← free m b
        return ⟨(.undefined, m'), dispatched (by
          exact .inl (.inl (.inr (.inr (.inr (.inr (.inr ext))))))) (by
          subst ef o
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.heapDel h)))))))⟩
      else none
    else if ext : ef = unaryExternal ctx "lean_dec" ∨ ef = unaryExternal ctx "lean_dec_ref" then
      if z : o = Offset.zero then
        let ⟨m', h⟩ ← release fuel m b
        return ⟨(.undefined, m'), dispatched (.inr (ext.imp_right Or.inl)) (by
          subst o
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.heapDec ext h)))))))⟩
      else none
    else none
  | ef, [.int v], m => do
    if ext : ef = ScalarBoxing.boxExternal ctx .uint32 then
      return ⟨(.long (taggedWord v.toNat), m), dispatched (.inl (.inr (.inr (.inr (.inr ext)))))
        (externalCall_dispatcher_iff.mpr (.inr (.inr (.inl
          (.uint32 ext rfl rfl rfl rfl)))))⟩
    else none
  | ef, [.long w], m => do
    if odd : w % 2 = 1 then
      if ext : ef = AdaptedHeader.isScalar then
        return ⟨(.int 1, m), dispatched (.inl (.inr (.inr (.inr (.inl ext))))) (by
          subst ef
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inl (.tagged odd))))))⟩
      else if ext : ef = unaryExternal ctx "lean_inc" then
        return ⟨(.undefined, m), dispatched (.inl (.inl (.inl ext))) (by
          subst ef
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.taggedInc odd)))))))⟩
      else if ext : ef = unaryExternal ctx "lean_dec" then
        return ⟨(.undefined, m), dispatched (.inr (.inl ext)) (by
          subst ef
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.taggedDec odd)))))))⟩
      else none
    else none
  | _, _, _ => none

end CertiLean.EndToEnd.Replay
