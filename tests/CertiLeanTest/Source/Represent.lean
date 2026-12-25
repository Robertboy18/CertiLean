/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.MkPair32
import CertiLean.Source.Claim.Represent
import CertiLean.Source.ClaimExternal

/-!
# Representations in memory: instances and an allocating call with total correctness

Instances of `Source.Claim.Represent`, `Source.Claim.MemRep` and their transport lemmas:

* `bool_transports`: `Bool` as an enumeration (`boolIndex`), by `enum_transports`;
* `natPair_transports`: a pair of tagged natural numbers as a constructor with tag `0` and two
  object fields (`natPairFields`), by `ctor_transports`.

`mkPair32` (`EndToEnd.MkPair32`) allocates its result with `lean_alloc_ctor`, stores two object
fields with `lean_ctor_set` and one `uint32` with `lean_ctor_set_uint32`:

* `pairRep`: `Pair32` in memory, `MemRep.ctor` with tag `0`, the object fields `first` and
  `second` as `lean_box(n)` and the four scalar bytes `zBytes third`;
* `mkPair32_returnsCorrectly`: the existential form, from `MkPair32.returns_dispatcher`;
* `pairClosed`: the C functions of `mkPair32`, `lean_ctor_set_uint32`, `lean_ctor_obj_cptr` and
  `lean_to_ctor` are closed under calls into themselves and into the payloads
  `lean_alloc_ctor` and `lean_ctor_set` of `GeneratedRuntime.Payload`
  (`externalCallsClosed_of_names`);
* `mkPair32_totalCorrect`: total correctness of `mkPair32` at its Lean definition in
  `clightModel checked (dispatcher checked)`, with the result read back from the final memory
  (`totalCorrect_of_externalCallsClosed_memory` with `externalsFunctional_dispatcher`); partial correctness
  is `mkPair32_totalCorrect.partialCorrect`. The inputs `a` and `b` are below the small-`Nat`
  bound (`PairInput`).
-/

namespace CertiLeanTest.Source.Represent

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Source.Claim
open CertiLean.EndToEnd (dispatcher dispatcherIds externalsFunctional_dispatcher clightContext)
open CertiLean.EndToEnd.MkPair32

noncomputable section

/-! ## Instances of the representations -/

/-- The constructor index of a `Bool`: `false` is `0` and `true` is `1`. -/
def boolIndex : Bool → UInt8
  | false => 0
  | true => 1

/-- `boolIndex` is injective. -/
theorem boolIndex_injective : ∀ b b', boolIndex b = boolIndex b' → b = b' := by
  decide

/-- `Bool` as an enumeration transports from the source to memory: an instance of
`enum_transports`. -/
theorem bool_transports :
    (Represent.enum boolIndex).Transports dispatcherIds
      (MemRep.enum boolIndex boolIndex_injective) :=
  enum_transports dispatcherIds boolIndex boolIndex_injective

/-- The two fields of a pair of natural numbers, tagged at the source and `lean_box(n)` in
memory. -/
def natPairFields : List (FieldRep dispatcherIds (Nat × Nat)) :=
  [⟨Nat, Prod.fst, Represent.nat, MemRep.nat, nat_transports dispatcherIds⟩,
    ⟨Nat, Prod.snd, Represent.nat, MemRep.nat, nat_transports dispatcherIds⟩]

/-- Two pairs with the same fields are equal. -/
theorem natPair_ext (p p' : Nat × Nat) (_ : (fun _ => 0) p = (fun _ => 0) p')
    (fields : ∀ field ∈ natPairFields, field.get p = field.get p') (_ : ([] : List UInt8) = []) :
    p = p' :=
  Prod.ext (fields _ (List.mem_cons_self ..))
    (fields _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- A pair of natural numbers as a constructor with tag `0` and two object fields transports from
the source to memory: an instance of `ctor_transports`. -/
theorem natPair_transports :
    (Represent.ctor (fun _ => 0) natPairFields).Transports dispatcherIds
      (MemRep.ctor dispatcherIds (fun _ => 0) natPairFields (fun _ => []) 0 (fun _ => rfl)
        natPair_ext) :=
  ctor_transports dispatcherIds (fun _ => 0) natPairFields natPair_ext

/-! ## `mkPair32` with total correctness -/

/-- The small-`Nat` bound of the 64-bit runtime. -/
abbrev bound : Nat := CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64

/-- The little-endian bytes of a `UInt32` determine it. -/
theorem zBytes_injective {z z' : UInt32} (h : zBytes z = zBytes z') : z = z' := by
  simp only [zBytes, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0 := congrArg UInt8.toNat h0
  have h1 := congrArg UInt8.toNat h1
  have h2 := congrArg UInt8.toNat h2
  have h3 := congrArg UInt8.toNat h3
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    UInt32.reduceToNat, Nat.reduceMod, Nat.reducePow] at h0 h1 h2 h3
  have lt := z.toNat_lt
  have lt' := z'.toNat_lt
  apply UInt32.toNat_inj.mp
  omega

/-- The object fields `first` and `second` of `Pair32`, tagged natural numbers. -/
def pairFields : List (FieldRep dispatcherIds Pair32) :=
  [⟨Nat, Pair32.first, Represent.nat, MemRep.nat, nat_transports dispatcherIds⟩,
    ⟨Nat, Pair32.second, Represent.nat, MemRep.nat, nat_transports dispatcherIds⟩]

/-- Two `Pair32` values with the same fields and scalar bytes are equal. -/
theorem pair_ext (p p' : Pair32) (_ : (fun _ => 0) p = (fun _ => 0) p')
    (fields : ∀ field ∈ pairFields, field.get p = field.get p')
    (scalars : zBytes p.third = zBytes p'.third) : p = p' := by
  have first : p.first = p'.first := fields _ (List.mem_cons_self ..)
  have second : p.second = p'.second :=
    fields _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases p
  cases p'
  simp only at first second scalars
  cases first
  cases second
  cases zBytes_injective scalars
  rfl

/-- `Pair32` in memory: a pointer to a valid block with tag `0` whose object fields `0` and `1`
are `lean_box` of `first` and `second` and whose four scalar bytes are `zBytes third`. -/
def pairRep : MemRep Pair32 :=
  MemRep.ctor dispatcherIds (fun _ => 0) pairFields (fun p => zBytes p.third) 4 (fun _ => rfl)
    pair_ext

/-- The inputs of `mkPair32`: two natural numbers below the small-`Nat` bound and a `UInt32`. -/
abbrev PairInput : Type := {n // n < bound} × {n // n < bound} × UInt32

/-- The calls of `mkPair32`'s C function on `lean_box(a)`, `lean_box(b)` and `z`, from every
memory and continuation. -/
def pairInputs : Inputs PairInput (ClightCall checked (dispatcher checked)) :=
  clightInputs checked (dispatcher checked) fun p => arguments p.1.1 p.2.1.1 p.2.2

/-- **`mkPair32` at Lean's spec, `ReturnsCorrectly` (neither partial correctness nor total correctness).** Every call of
the C function of `mkPair32` (`pairInputs`) has a run in `clightModel checked (dispatcher checked)`
that returns a value representing `mkPair32 a b z` in its final memory (`pairRep`), by
`MkPair32.returns_dispatcher`. -/
theorem mkPair32_returnsCorrectly :
    ReturnsCorrectly (clightMemoryRun checked (dispatcher checked) lowered.function) pairInputs
      (pairRep.outputs checked (dispatcher checked)) fun p => mkPair32 p.1.1 p.2.1.1 p.2.2 := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, z⟩ x hx
  obtain ⟨traces, finalMemory, block, steps, valid, -, -, tagRead, firstRead, secondRead,
    scalarReads⟩ := returns_dispatcher ha hb z x.memory x.continuation
  refine ⟨(.pointer block Offset.zero, finalMemory), ⟨traces, ?_⟩, block, rfl, valid,
    show (0 : Nat) < UInt32.size by decide, tagRead, ?_, scalarReads⟩
  · change x.arguments = arguments a b z at hx
    rw [hx]
    exact steps
  · intro index field hfield
    match index, hfield with
    | 0, hfield =>
      cases Option.some.inj hfield
      exact ⟨_, firstRead, ha, rfl⟩
    | 1, hfield =>
      cases Option.some.inj hfield
      exact ⟨_, secondRead, hb, rfl⟩
    | _ + 2, hfield => cases hfield

/-- The C functions that a call of `mkPair32` runs: its own, `lean_ctor_set_uint32` and the header
functions it calls. -/
def pairNames : List String :=
  [definition.name, "lean_ctor_set_uint32", "lean_ctor_obj_cptr", "lean_to_ctor"]

/-- The runtime functions that a call of `mkPair32` calls: `lean_alloc_ctor` and
`lean_ctor_set`. -/
def pairExternals : List String := ["lean_alloc_ctor", "lean_ctor_set"]

/-- Each name of `pairNames` defines an internal function whose body calls only the functions of
`pairExternals ++ pairNames` and whose parameters and locals avoid their names, by `kernel_rfl`
(a helper for `pairClosed`, no compilation claim). -/
theorem pairNames_check : namesClosedCheck checked pairExternals pairNames = true := by
  kernel_rfl

/-- `lean_alloc_ctor` is the external function of `ConstructorAllocation`. -/
theorem allocCtor_fundef :
    namedFundef checked "lean_alloc_ctor" =
      some (.external (ConstructorAllocation.external clightContext)
        ConstructorAllocation.clightParameters
        (RuntimeHeaderClight.objectPointerType clightContext)
        Clight.defaultCallingConvention) := by
  kernel_rfl

/-- `lean_ctor_set` is the external object setter. -/
theorem ctorSet_fundef :
    namedFundef checked "lean_ctor_set" =
      some (.external (Clight1.ObjectSet.setterExternal clightContext)
        (Clight1.ObjectSet.setterClightParameters clightContext) .void
        Clight.defaultCallingConvention) := by
  kernel_rfl

/-- The functions named by `pairNames` are closed under calls into themselves and into the
payloads of the generated runtime (`GeneratedRuntime.Payload`: `lean_alloc_ctor` and
`lean_ctor_set`) in `clightModel checked (dispatcher checked)` with the Clight1 entry, by
`externalCallsClosed_of_names`: the `ExternalCallsClosed` premise of total correctness. -/
theorem pairClosed :
    ClightSemantics.ExternalCallsClosed (clightModel checked (dispatcher checked))
      (Clight1FunctionEntry checked (dispatcher checked)) (NamedFunctions checked pairNames)
      GeneratedRuntime.Payload (namedCallee checked (pairExternals ++ pairNames)) := by
  refine externalCallsClosed_of_names programCertificate.definitionNamesNodup pairNames_check ?_
  intro name member fundef hfundef
  simp only [pairExternals, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · rw [allocCtor_fundef] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inr (.inl rfl)⟩
  · rw [ctorSet_fundef] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inr (.inr (.inl rfl))⟩

/-- **Total correctness of `mkPair32` at Lean's spec, with an allocated result.** In
`clightModel checked (dispatcher checked)` (the generated runtime over the empty interface), every
execution of the C function of `mkPair32` from a call on `lean_box(a)`, `lean_box(b)` and `z`
(`a` and `b` below the small-`Nat` bound) in any memory at a call continuation ends, and every
outcome at which it ends is a pointer to a block representing `mkPair32 a b z` in the final memory
(`pairRep`), by `totalCorrect_of_externalCallsClosed_memory` with `pairClosed`,
`externalsFunctional_dispatcher` and `mkPair32_returnsCorrectly`. Partial correctness is its
`partialCorrect`. -/
theorem mkPair32_totalCorrect :
    TotalCorrect (clightMemorySystem checked (dispatcher checked) lowered.function)
      (pairInputs.atCalls fun _ _ h => h) (pairRep.outputs checked (dispatcher checked))
      fun p => mkPair32 p.1.1 p.2.1.1 p.2.2 :=
  totalCorrect_of_externalCallsClosed_memory pairClosed
    (externalsFunctional_dispatcher checked checked)
    (show NamedFunctions checked pairNames lowered.function from ⟨definition.name,
      List.mem_cons_self .., by
      show (match checked.input.definitions.lookup identifier with
        | some (.function fundef) => some fundef
        | _ => none) = _
      rw [lookup_identifier]⟩)
    (fun _ _ h => h) (fun _ _ _ h => h) mkPair32_returnsCorrectly

end

end CertiLeanTest.Source.Represent
