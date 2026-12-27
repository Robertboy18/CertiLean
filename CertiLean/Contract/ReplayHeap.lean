/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Link
public import CertiLean.Contract.Replay
public import CertiLean.Contract.Runtime.ReleaseFunctional
public import CertiLean.Simulation.Concrete.Data.GeneratedClosures
public import CertiLean.Source.ClaimExternal

/-!
# Checked runtime calls for Clight replay

These handlers construct calls in the existing dispatcher. Its functionality theorems
exclude any other result and memory for the same external, arguments and initial memory.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Replay

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.RefCountRuntimeLayer
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

local notation "ctx" => LP64ClightContext.context

open CertiLean.Runtime.RcModel in
/-- Reduce the ordinary increment without evaluating the platform width in the kernel.
For larger increments keep the full runtime operation. -/
def increment (m : Memory.State) (b : Block) (n : Nat) :
    Option { m' // IncrementMemory m b (USize.ofNat n) m' } := do
  let ⟨rc, read⟩ ← (countAt? m b).attach
  let count := if n ≤ 0x10000 then
      if isSt rc then rc + (UInt32.ofNat n).toInt32
      else if rc.toUInt32 > LEAN_RC_STICKY.toUInt32 then rc - (UInt32.ofNat n).toInt32
      else rc
    else incRefN rc (USize.ofNat n)
  have eq : incRefN rc (USize.ofNat n) = count := by
    unfold count
    split
    · exact incRefN_ofNat rc (by assumption)
    · rfl
  if same : count = rc then
    return ⟨m, rc, countAt?_sound read, .inr ⟨eq.trans same, rfl⟩⟩
  let ⟨m', store⟩ ← (m.store .int32 b 0 (.int count.toUInt32)).attach
  return ⟨m', rc, countAt?_sound read, .inl (by rw [eq]; exact store)⟩

private theorem dispatched {p : CheckedProgram} {ef : Clight.ExternalFunction}
    {vs : List Value} {m : Memory.State} {out : Value × Memory.State}
    (allowed : GeneratedRuntime.Payload ef ∨ ReleaseExternal ef)
    (call : (dispatcher p).externalCall ef vs m () out.1 out.2) :
    Effect (dispatcher p) ef vs m out :=
  ⟨⟨(), call⟩, fun other =>
    (externalsFunctional_dispatcher_payloadRelease p p allowed other call).2⟩

/-- Allocate a constructor object with tag `tag`, `fields` object fields, `usizeFields` `usize`
fields and `size` scalar bytes, with a proof of `ConstructorAllocationMemory`: `constructorBlockMemory`,
the count 1 stored at offset 0, then the carrier word at offset 4 stored with the tag and field
count inserted (`setHeaderTagOther`). `none` when one of these steps fails. -/
def allocCtor (m : Memory.State) (tag fields size : Nat) (usizeFields : Nat := 0) :
    Option { m' // ConstructorAllocationMemory m m' tag fields usizeFields size } := do
  let ⟨rc, hrc⟩ ← ((constructorBlockMemory m (constructorAllocationBytes fields usizeFields size)).bind
    fun mem => mem.store .int32 m.nextBlock 0 (.int Word32.one)).attach
  let ⟨.int carrier, hload⟩ ← (rc.load .int32 m.nextBlock 4).attach | none
  let ⟨m', hstore⟩ ← (rc.store .int32 m.nextBlock 4
    (.int (setHeaderTagOther carrier tag fields))).attach
  return ⟨m', rc, hrc, carrier, hload, hstore⟩

/-- Both wide LP64 box helpers allocate a zero-tag constructor with an eight-byte
payload. Keep the scalar kind in the existing allocation contract. -/
def boxWord (usize : Bool) : Operation :=
  let scalar (w : UInt64) : AllocatingBoxedScalar := if usize then .usize w else .uint64 w
  { rule := fun vs m v m' => ∃ w, vs = [.long w] ∧ v = .pointer m.nextBlock Offset.zero ∧
      BoxedScalarAllocationMemory m m' (scalar w)
    unique := by
      rintro _ _ _ _ _ _ ⟨w,rfl,rfl,_,alloc,store⟩ ⟨w',eq,rfl,_,alloc',store'⟩
      cases eq
      cases alloc.functional alloc' rfl
      exact ⟨rfl, Option.some.inj (store.symm.trans store')⟩
    check := fun _ => fun
      | [.long w], m => do
        let ⟨header, alloc⟩ ← allocCtor m 0 0 (scalar w).scalarBytes (scalar w).usizeFields
        let ⟨m', store⟩ ← (header.store .int64 m.nextBlock AllocatingBoxedScalar.payloadOffset
          (.long w)).attach
        return ⟨(.pointer m.nextBlock Offset.zero, m'), w, rfl, rfl, header,
          alloc, by cases usize <;> exact store⟩
      | _, _ => none }

/-- Both wide-word boxes share the same header and payload offset, so the
payload load determines the result without consulting the original scalar kind. -/
def unboxWord : Operation where
  rule vs m v m' := ∃ b w, vs = [.pointer b Offset.zero] ∧
    m.load .int32 b 4 = some (.int (packedConstructorHeader 0 0 16)) ∧
    m.load .int64 b AllocatingBoxedScalar.payloadOffset = some (.long w) ∧
    v = .long w ∧ m' = m
  unique := by
    rintro _ _ _ _ _ _ ⟨_,_,rfl,_,h,rfl,rfl⟩ ⟨_,_,eq,_,k,rfl,rfl⟩
    cases eq
    exact ⟨Option.some.inj (h.symm.trans k), rfl⟩
  check _
    | [.pointer b o], m => do
      if ok : o = Offset.zero ∧ m.load .int32 b 4 = some (.int (packedConstructorHeader 0 0 16)) then
        let ⟨.long w, read⟩ ← (m.load .int64 b AllocatingBoxedScalar.payloadOffset).attach | none
        return ⟨(.long w, m), b, w, by rw [ok.1], ok.2, read, rfl, rfl⟩
      else none
    | _, _ => none

/-- Every successful wide-word box can be read back without changing its memory. -/
theorem unboxWord_of_boxWord {usize : Bool} {w : UInt64} {m m' : Memory.State} {v : Value}
    (box : (boxWord usize).rule [.long w] m v m') :
    unboxWord.rule [v] m' (.long w) m' := by
  obtain ⟨x, eq, rfl, header, alloc, store⟩ := box
  cases eq
  obtain ⟨_, rc, _, _, hd⟩ := alloc.exists_stores
  have h : rc.store .int32 m.nextBlock 4 (.int (packedConstructorHeader 0 0 16)) =
      some header := by
    cases usize
    · rw [← show constructorBlockBytes 0 0 8 = 16 by decide]
      exact hd
    · rw [← show constructorBlockBytes 0 1 0 = 16 by decide]
      exact hd
  have put : header.store .int64 m.nextBlock AllocatingBoxedScalar.payloadOffset (.long w) =
      some m' := by cases usize <;> exact store
  refine ⟨_, _, rfl, ?_, ?_, rfl, rfl⟩
  · rw [Memory.State.load_store_other_same_block put (Or.inr (by decide)),
        Memory.State.load_store_same h,
        Memory.decode_encode_of_canonical (type := ProjectionHeaderClight.signedIntType) (chunk := .int32)
          (value := .int (packedConstructorHeader 0 0 16)) (by rfl) (by rfl)]
  · rw [Memory.State.load_store_same put,
        Memory.decode_encode_of_canonical (type := ScalarClight.uint64Type) (chunk := .int64)
          (value := .long w) (by rfl) trivial]

/-- Exact signatures for the four allocating or reading LP64 word helpers. -/
def wideBoxOperation (ef : Clight.ExternalFunction) : Option Operation :=
  let unbox (name : String) (ty : Clight.CType) := ToClight.externalFunction ctx name
    (ToClight.externalSignature [RuntimeHeaderClight.objectPointerType ctx] ty
      Clight.defaultCallingConvention)
  if ef = ScalarBoxing.boxExternal ctx .uint64 then some (boxWord false)
  else if ef = ScalarBoxing.boxExternal ctx .usize then some (boxWord true)
  else if ef = unbox "lean_unbox_uint64" ScalarClight.uint64Type ∨
      ef = unbox "lean_unbox_usize" (ScalarClight.sizeType ctx) then some unboxWord
  else none

/-- Free the constructor object at `b`, with a proof of `ConstructorFree`: read the `m_tag` field of
its header and, when the tag is at most `maxCtorTag`, `mallocFree` the block. `none` when the tag
cannot be read, is larger, or the free fails. -/
def free (m : Memory.State) (b : Block) :
    Option { m' // ConstructorFree m b m' } := do
  let ⟨tag, read⟩ ← (headerField? m b 24 8).attach
  if fit : tag ≤ RuntimeLimits.lean64.maxCtorTag then
    let ⟨m', hfree⟩ ← (m.mallocFree b).attach
    return ⟨m', .intro (headerField?_sound read) fit hfree⟩
  else none

open CertiLean.Runtime (SpecialTag)

/-- The words that the release of a thunk or a reference drops unless they are null
(`nullableWords`), from the `m_tag` `tag` of its block. -/
def cellWords? (tag : Nat) :
    Option { words : List Nat //
      ∃ kind, nullableWords kind = some words ∧ tag = SpecialTag.encode kind } :=
  if h : tag = SpecialTag.encode .thunk then some ⟨[1, 0], .thunk, rfl, h⟩
  else if h : tag = SpecialTag.encode .ref then some ⟨[0], .ref, rfl, h⟩
  else none

/-- The 64-bit integer of a read, 0 when it gives another value. -/
private def longOf : Option Value → UInt64
  | some (.long word) => word
  | _ => 0

/-- The 32-bit integer of a read, 0 when it gives another value. -/
private def intOf : Option Value → UInt32
  | some (.int word) => word
  | _ => 0

/-- `SizedBlock` is decided by reading its words: the capacity, the size word, of a scalar array the
size of an element, and of an external object its class. -/
@[no_expose] instance (kind : SpecialTag) (m : Memory.State) (b : Block) : Decidable (SizedBlock kind m b) :=
  let capacity := longOf (m.load .int64 b 16)
  let other := intOf (Memory.dereferenceLocation ProjectionHeaderClight.signedIntType m b
    Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8))
  match kind with
  | .string => decidable_of_iff
      (m.load .int64 b 16 = some (.long capacity) ∧
        m.load .int64 b (-8) = some (.long (32 + capacity)))
      ⟨fun words => ⟨_, words⟩, fun ⟨_, words⟩ => by
        simp only [capacity, words.1, longOf, words.2, and_self]⟩
  | .array => decidable_of_iff
      (m.load .int64 b 16 = some (.long capacity) ∧
        m.load .int64 b (-8) = some (.long (24 + 8 * capacity)))
      ⟨fun words => ⟨_, words⟩, fun ⟨_, words⟩ => by
        simp only [capacity, words.1, longOf, words.2, and_self]⟩
  | .scalarArray => decidable_of_iff
      (Memory.dereferenceLocation ProjectionHeaderClight.signedIntType m b
          Layout.packedHeaderOffset (.bits .i32 .unsigned 16 8) = some (.int other) ∧
        m.load .int64 b 16 = some (.long capacity) ∧
          m.load .int64 b (-8) = some (.long (24 + (other &&& 0x7f).toUInt64 * capacity)))
      ⟨fun words => ⟨_, _, words⟩, fun ⟨_, _, field, words⟩ => by
        unfold Memory.dereference at field
        simp only [other, capacity, field, words.1, intOf, longOf, words.2, and_self]⟩
  | .external =>
    let cls := ((m.load .int64 b 8).map classOf).getD 0
    decidable_of_iff
      (CertiLean.Runtime.PlainClass cls ∧ m.load .int64 b 8 = some (classWord cls))
      ⟨fun words => ⟨_, words⟩, fun ⟨_, plain, word⟩ => by
        simp only [cls, word, Option.map_some, Option.getD_some, classOf_classWord, plain, and_self]⟩
  | .closure | .structArray | .mpz | .thunk | .task | .ref | .promise | .reserved => isTrue trivial

/-- Follow the runtime deletion worklist, including children of different kinds. Each
successful branch constructs the corresponding dispatcher proof on the actual memory. A string, an
array and a scalar array are freed only when the size that the C computes from the capacity is the
size of the block, and an external object only when its class is plain (`SizedBlock`). -/
def cascade : Nat → (m : Memory.State) → (todo : List Block) →
    Option { m' // Cascade m todo m' }
  | _, m, [] => some ⟨m, .done⟩
  | 0, _, _ :: _ => none
  | fuel + 1, m, b :: todo => do
    let ⟨tag, read⟩ ← (headerField? m b 24 8).attach
    if h : tag = SpecialTag.encode .closure then
      let ⟨.int n, fixed⟩ ← (m.load .int16Unsigned b 18).attach | none
      let ⟨(mid, next), drops⟩ ← (fieldDrops? b 2 n.toNat m todo).attach
      let ⟨after, freed⟩ ← (mid.mallocFree b).attach
      let ⟨last, rest⟩ ← cascade fuel after next
      return ⟨last, .closure (.intro (headerField?_sound (h ▸ read))
        (by rw [UInt32.ofNat_toNat]; exact fixed) n.toNat_lt (fieldDrops?_sound drops) freed) rest⟩
    else if h : tag = SpecialTag.encode .array then
      let ⟨.long n, size⟩ ← (m.load .int64 b 8).attach | none
      let ⟨(mid, next), drops⟩ ← (fieldDrops? b 2 n.toNat m todo).attach
      if sized : SizedBlock .array mid b then
        let ⟨after, freed⟩ ← (mid.mallocFree b).attach
        let ⟨last, rest⟩ ← cascade fuel after next
        return ⟨last, .array (.intro (headerField?_sound (h ▸ read)) size
          (fieldDrops?_sound drops) sized freed) rest⟩
      else none
    else if let some ⟨words, cell⟩ := cellWords? tag then
      let ⟨(mid, next), drops⟩ ← (nullableDrops? b words m todo).attach
      let ⟨after, freed⟩ ← (mid.mallocFree b).attach
      let ⟨last, rest⟩ ← cascade fuel after next
      return ⟨last, .cell (cell.elim fun _ ⟨slots, same⟩ => .intro slots
        (headerField?_sound (same ▸ read)) (nullableDrops?_sound drops) freed) rest⟩
    else if tag ≤ RuntimeLimits.lean64.maxCtorTag then
      let ⟨(mid, next), step⟩ ← (constructorRelease? m b todo).attach
      let ⟨last, rest⟩ ← cascade fuel mid next
      return ⟨last, .next (constructorRelease?_sound step) rest⟩
    else
      let ⟨mid, freed⟩ ← (m.mallocFree b).attach
      let ⟨last, rest⟩ ← cascade fuel mid todo
      if h : tag = SpecialTag.encode .mpz then
        return ⟨last, .mpz (.intro (headerField?_sound (h ▸ read)) freed) rest⟩
      else if h : tag = SpecialTag.encode .string then
        if sized : SizedBlock .string m b then
          return ⟨last, .scalar (.intro (.inl rfl) (headerField?_sound (h ▸ read)) sized freed)
            rest⟩
        else none
      else if h : tag = SpecialTag.encode .scalarArray then
        if sized : SizedBlock .scalarArray m b then
          return ⟨last, .scalar (.intro (.inr (.inl rfl)) (headerField?_sound (h ▸ read)) sized
            freed) rest⟩
        else none
      else if h : tag = SpecialTag.encode .external then
        if sized : SizedBlock .external m b then
          return ⟨last, .scalar (.intro (.inr (.inr rfl)) (headerField?_sound (h ▸ read)) sized
            freed) rest⟩
        else none
      else none

/-- The direct cold entry and the cold branch of a decrement use the same
worklist. Reuse the count already read by the caller. -/
def cold (fuel : Nat) (m : Memory.State) (b : Block) (rc : Int32)
    (count : DecRef.CountAt m b Offset.zero rc) : Option {m' // ColdRelease m b m'} := do
  match h : CertiLean.Runtime.RcModel.decRefCold rc with
  | none =>
    let ⟨m', proof⟩ ← cascade fuel m [b]
    return ⟨m', .released count h proof⟩
  | some next =>
    if same : next = rc then
      return ⟨m, .retained count (same ▸ h)⟩
    else
      let ⟨m', store⟩ ← (m.store .int32 b 0 (.int next.toUInt32)).attach
      return ⟨m', .counted count h same store⟩

/-- The effect of `lean_dec_ref` on the object at `b`, with a proof of `DecRefRuntimeLayer.Release`:
a count above 1 is decremented and stored, a count of 0 (persistent) leaves the memory unchanged,
and any other count runs `cold` with `fuel`. `none` when the count cannot be read or a step
fails. -/
def release (fuel : Nat) (m : Memory.State) (b : Block) :
    Option { m' // DecRefRuntimeLayer.Release m b m' } := do
  let ⟨rc, read⟩ ← (countAt? m b).attach
  if above : 1 < rc then
    let ⟨m', store⟩ ← (m.store .int32 b 0 (.int (rc - 1).toUInt32)).attach
    return ⟨m', .decrement_of_lt (countAt?_sound read) above store⟩
  else if zero : rc = 0 then
    return ⟨m, .persistent (countAt?_sound (zero ▸ read))⟩
  else
    let ⟨m', proof⟩ ← cold fuel m b rc (countAt?_sound read)
    return ⟨m', .cold (countAt?_sound read) above zero proof⟩

/-- A release relation for one object field: `drop m b m'` when releasing the object at `b` from
`m` can give `m'`. -/
abbrev Drop := Memory.State → Block → Memory.State → Prop

/-- The field loop of `lean_dec_ref_known`, parameterized by the release relation `drop` for an
object field: `Fields drop b i n m m'` when the `n` object fields of the object at `b` from field
`i` on, each read as the 8-byte word at byte `8 + 8 * index` of the memory left by the previous
one, take `m` to `m'`. An odd (tagged scalar) word is skipped and a pointer at offset zero is
released by `drop`. With `DecRefRuntimeLayer.Release` it is `KnownDrops` (`Fields.known`). -/
inductive Fields (drop : Drop) (b : Block) : Nat → Nat → Memory.State → Memory.State → Prop
  | done : Fields drop b i 0 m m
  | scalar {m : Memory.State} {word : UInt64}
      (read : m.load .int64 b (Int.ofNat (8 + 8*i)) = some (.long word))
      (odd : word % 2 = 1)
      (rest : Fields drop b (i+1) n m m') : Fields drop b i (n+1) m m'
  | heap {m : Memory.State} (read : m.load .int64 b (Int.ofNat (8 + 8*i)) = some (.pointer child Offset.zero))
      (dec : drop m child mid)
      (rest : Fields drop b (i+1) n mid m') : Fields drop b i (n+1) m m'

/-- With `DecRefRuntimeLayer.Release` as the field release, a `Fields` run is a `KnownDrops` run with
the same fields and memories. -/
theorem Fields.known {b i n m m'} (h : Fields DecRefRuntimeLayer.Release b i n m m') :
    KnownDrops b i n m m' := by
  induction h with
  | done => exact .done
  | scalar read odd _ ih => exact .scalar read odd ih
  | heap read dec _ ih => exact .heap read dec ih

/-- When `drop` gives at most one memory for each memory and block, two `Fields drop` runs from
the same object, fields and memory end in the same memory. -/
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

/-- Run the field loop for `n` fields of the object at `b` from field `i` on, computing each field
release with `step`, and return the final memory with a proof of `Fields drop`. `none` when a field
word is neither odd nor a pointer at offset zero, a load fails, or a `step` returns `none`. -/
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

open CertiLean.EmitC.Correspondence (ScalarFieldType)

private inductive Setter
  | tag
  | scalar (type : ScalarFieldType)

/-- Look up the field width by the emitted C name. The handler separately
checks the full external signature before constructing a dispatcher call. -/
private def setterType : Clight.ExternalFunction → Option Setter
  | .external name _ =>
    if name == "lean_ctor_set_tag" then some .tag
    else if name == ScalarFieldType.uint8.update then some (.scalar .uint8)
    else if name == ScalarFieldType.uint16.update then some (.scalar .uint16)
    else if name == ScalarFieldType.uint32.update then some (.scalar .uint32)
    else if name == ScalarFieldType.uint64.update then some (.scalar .uint64)
    else if name == ScalarFieldType.float32.update then some (.scalar .float32)
    else if name == ScalarFieldType.float.update then some (.scalar .float)
    else none
  | _ => none

/-- A runtime scalar setter name identifies its field type uniquely. -/
private theorem setterType_scalar (ty : ScalarFieldType) :
    setterType (ScalarSetRuntimeLayer.scalarExternal ctx ty) = some (.scalar ty) := by
  cases ty <;> rfl

/-- Only the scalar setter layer can handle a field or tag setter. Eliminate
all other dispatcher calls by their names before comparing assignments. -/
private theorem setterCall {p : CheckedProgram} {m m' : Memory.State}
    {ef : Clight.ExternalFunction} {args : List Value} {t} {w} {kind : Setter}
    (key : setterType ef = some kind) (other : (dispatcher p).externalCall ef args m t w m') :
    ∃ (r : Runtime.Interface) (tr : r.Trace), ScalarSetRuntimeLayer.Call r p ef args m tr w m' := by
  have isolate {r : Runtime.Interface} {tr : r.Trace}
      (call : ClosureRuntimeLayer.Call r ef args m tr w m' ∨
        ConstructorRuntimeLayer.Call r p dispatcherIds ef args m tr w m' ∨
        ScalarBoxingRuntimeLayer.Call r ef args m tr w m' ∨
        IsScalarRuntimeLayer.Call r ef args m tr w m' ∨
        ScalarSetRuntimeLayer.Call r p ef args m tr w m') :
      ∃ (base : Runtime.Interface) (trace : base.Trace),
        ScalarSetRuntimeLayer.Call base p ef args m trace w m' := by
    rcases call with h|h|h|h|h
    · cases h <;> subst_vars <;> cases key
    · cases h <;> subst_vars <;> cases key
    · cases h with
      | uint32 => subst_vars; cases key
      | allocating => cases ‹AllocatingBoxedScalar› <;> subst_vars <;> cases key
    · cases h <;> cases key
    · exact ⟨_, _, h⟩
  rcases externalCall_dispatcher_iff.mp other with h|h|h|h|h|h
  · exact isolate (.inl h)
  · exact isolate (.inr (.inl h))
  · exact isolate (.inr (.inr (.inl h)))
  · exact isolate (.inr (.inr (.inr (.inl h))))
  · exact isolate (.inr (.inr (.inr (.inr h))))
  · rcases h.payload with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;> cases key

/-- The scalar layer uses byte offsets from the constructor payload, including
for wide values. The external name fixes the access type and the second
argument fixes the offset, leaving only the checked assignment as a successor. -/
theorem scalarSetEffect {p : CheckedProgram} {m out : Memory.State} {b : Block}
    {i : UInt32} {v : Value} {ef : Clight.ExternalFunction} (ty : ScalarFieldType)
    (ext : ef = ScalarSetRuntimeLayer.scalarExternal ctx ty)
    (write : Memory.assign p.composites (ScalarSetHeaderClight.clightValueType ty) m b
      (ScalarSetRuntimeLayer.scalarOffset i.toNat) .full v out) :
    Effect (dispatcher p) ef [.pointer b Offset.zero, .int i, v] m (.undefined, out) := by
  refine ⟨⟨(), externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inl
    (.scalar ty i.toNat_lt ext (by simp [constructorNaturalValue]) rfl rfl write))))))⟩, ?_⟩
  intro t w m' other
  have key : setterType ef = some (.scalar ty) := ext.symm ▸ setterType_scalar ty
  obtain ⟨r, tr, h⟩ := setterCall key other
  cases h with
  | scalar field fit eq args _ result stored =>
    rw [eq, setterType_scalar] at key
    cases key
    simp only [constructorNaturalValue, List.cons.injEq, Value.pointer.injEq,
      Value.int.injEq, and_true] at args
    obtain ⟨rfl, hi, rfl⟩ := args
    have heq := congrArg UInt32.toNat hi
    rw [UInt32.toNat_ofNat_of_lt' fit] at heq
    rw [heq] at write
    exact ⟨result, Option.some.inj (stored.symm.trans write)⟩
  | usize _ eq => rw [eq] at key; cases key
  | setTag _ _ args => cases args

/-- The constructor tag setter is already a dispatcher call. Its two arguments
exclude the other scalar setters, and the packed-header assignment determines
the complete successor memory. -/
theorem setTagEffect {p : CheckedProgram} {m out : Memory.State} {b : Block} {tag : UInt32}
    (fit : tag.toNat < 256)
    (write : Memory.assign p.composites ProjectionHeaderClight.signedIntType m b
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag) out) :
    Effect (dispatcher p) (ScalarSetRuntimeLayer.setTagExternal ctx)
      [.pointer b Offset.zero, .int tag] m (.undefined, out) := by
  refine ⟨⟨(), externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr
    (.inl (.setTag fit rfl rfl rfl rfl write))))))⟩, ?_⟩
  intro t v m' other
  have key : setterType (ScalarSetRuntimeLayer.setTagExternal ctx) = some .tag := rfl
  obtain ⟨r, tr, h⟩ := setterCall key other
  cases h with
  | scalar _ _ _ args | usize _ _ args => cases args
  | setTag _ _ args _ result stored =>
    cases args
    exact ⟨result, Option.some.inj (stored.symm.trans write)⟩

/-- Check the exact external signature and memory transition at each call. The fuel also
bounds the worklist of the reference-count deletion loop. -/
@[no_expose] def heap (p : CheckedProgram) (fuel : Nat) : Handler (dispatcher p)
  | ef, [.int tag, .int fields, .int size], m => do
    if ext : ef = ConstructorAllocation.external ctx then
      if fit : tag.toNat ≤ RuntimeLimits.lean64.maxCtorTag ∧
          fields.toNat < RuntimeLimits.lean64.maxCtorFields ∧
          constructorScalarBytes 0 size.toNat < RuntimeLimits.lean64.maxCtorScalarBytes then
        let ⟨m', h⟩ ← allocCtor m tag.toNat fields.toNat size.toNat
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
    else if let some (.scalar ty) := setterType ef then
      if ok : ef = ScalarSetRuntimeLayer.scalarExternal ctx ty ∧ o = Offset.zero then
        let ⟨m', write⟩ ← (Memory.assignLocation p.composites
          (ScalarSetHeaderClight.clightValueType ty) m b (ScalarSetRuntimeLayer.scalarOffset i.toNat)
          .full v).attach
        return ⟨(.undefined, m'), by
          rw [ok.2]
          exact scalarSetEffect ty ok.1 write⟩
      else none
    else closure p ef b o i v m
  | ef, [.pointer b o, .long n], m => do
    if ext : ef = countedExternal ctx "lean_inc_n" ∨ ef = countedExternal ctx "lean_inc_ref_n" then
      if z : o = Offset.zero then
        let ⟨m', inc⟩ ← increment m b n.toNat
        return ⟨(.undefined, m'), dispatched
          (.inl (.inl (.inr (.inr (ext.imp_right Or.inl))))) (by
            subst o
            rw [USize.ofNat_uInt64ToNat] at inc
            exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
              (.heapIncN ext inc)))))))⟩
      else none
    else none
  | ef, [.long w, .long _], m => do
    if ext : ef = countedExternal ctx "lean_inc_n" then
      if odd : w % 2 = 1 then
        return ⟨(.undefined, m), dispatched (.inl (.inl (.inr (.inr (.inl ext))))) (by
          subst ef
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.taggedIncN odd)))))))⟩
      else none
    else none
  | ef, [.pointer b o, .int n], m => do
    if ext : ef = ScalarSetRuntimeLayer.setTagExternal ctx then
      if ok : o = Offset.zero ∧ n.toNat ≤ RuntimeLimits.lean64.maxCtorTag then
        let ⟨out, write⟩ ← (Memory.assignLocation p.composites ProjectionHeaderClight.signedIntType
          m b Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int n)).attach
        return ⟨(.undefined, out), by
          rw [ext, ok.1]
          exact setTagEffect (Nat.lt_of_le_of_lt ok.2 (by decide)) write⟩
      else none
    else if ext : ef = knownExternal ctx then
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
        let ⟨m', inc⟩ ← increment m b 1
        return ⟨(.undefined, m'), dispatched (.inl (.inl (ext.imp_right Or.inl))) (by
          subst o
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.heapInc ext inc)))))))⟩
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
    else if ext : ef = unaryExternal ctx "lean_dec_ref_cold" then
      if z : o = Offset.zero then
        let ⟨rc, read⟩ ← (countAt? m b).attach
        let ⟨m', proof⟩ ← cold fuel m b rc (countAt?_sound read)
        return ⟨(.undefined, m'), dispatched (.inl (.inl (.inr (.inr (.inr (.inr (.inl ext))))))) (by
          subst ef o
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.decRefCold proof)))))))⟩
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
      else if ext : ef = unaryExternal ctx "lean_del_object" then
        return ⟨(.undefined, m), dispatched (.inl (.inl (.inr (.inr (.inr (.inr (.inr ext))))))) (by
          subst ef
          exact externalCall_dispatcher_iff.mpr (.inr (.inr (.inr (.inr (.inr
            (.taggedDel odd)))))))⟩
      else none
    else none
  | _, _, _ => none

end CertiLean.EndToEnd.Replay
