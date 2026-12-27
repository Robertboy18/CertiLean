/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Unpacked

/-!
# Checking the stores of a newly allocated constructor

The same scan handles consecutive stores and stores interleaved with small scalar unboxes.
The second form requires the runtime facts in `FillSupport`. The scanner never crosses
a general call or a decrement of a different operand.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RouteWitness

open Lean Lean.Compiler.LCNF CertiLean.EmitC
open CertiLean.CompCert.V318

/-- Constructors must have no `size_t` fields and fewer than eight scalar bytes.
All other values pass. -/
def smallCheck : LetValue .impure → Bool
  | .ctor info _ => info.usize == 0 && decide (info.ssize < 8)
  | _ => true

/-- `smallCheck` is sound. -/
theorem smallCheck_sound {value : LetValue .impure} (valid : smallCheck value = true)
    ⦃info : CtorInfo⦄ ⦃arguments : Array (Arg .impure)⦄ (shape : value = .ctor info arguments) :
    info.usize = 0 ∧ info.ssize < 8 := by
  subst shape
  simpa [smallCheck] using valid

section
attribute [local instance high] EmitC.Utf8.Name.bytesDecEq

/-- Accept a tagged unbox only when its target preserves the source and pending object. -/
private def unpack? (x : FVarId) (d : LetDecl .impure) : Option FVarId :=
  match d.value with
  | .unbox y =>
      if ScalarUnbox.check d.type ∧ x.name ≠ d.fvarId.name ∧ y.name ≠ d.fvarId.name then
        some y
      else none
  | _ => none

/-- A successful check identifies both the unboxed operand and the two locals
whose values the assignment leaves unchanged. -/
private theorem unpack?_sound {x y : FVarId} {d : LetDecl .impure}
    (found : unpack? x d = some y) :
    d.value = .unbox y ∧ ScalarUnbox.check d.type = true ∧
      x.name ≠ d.fvarId.name ∧ y.name ≠ d.fvarId.name := by
  unfold unpack? at found
  split at found
  · split at found
    · cases found
      exact ⟨by assumption, by assumption⟩
    · cases found
  · cases found

/-- Stop as soon as every slot is readable. Only aligned, in-range writes to the
fresh local set bits in the mask. An unpack, when enabled, leaves the mask untouched. -/
@[no_expose] def scanFill? (loads : Bool) (x : FVarId) (info : CtorInfo) (m : ScalarMask) (code : Code .impure) :
    Option (Code .impure) :=
  if m.covers info.usize info.ssize then some code else
    match code with
    | .sset obj w k _ ty next =>
      if obj.name = x.name ∧ w = info.size + info.usize ∧
          k + (CertiLean.scalarByteWidth? ty).getD 0 ≤ info.ssize ∧ 8 * w + k < UInt32.size ∧
          Int.ofNat (8 + 8 * w + k) % ScalarSetRuntimeLayer.storeAlignment ty = 0 then
        scanFill? loads x info (ScalarMask.scalar k ty info m) next
      else none
    | .uset obj i _ next =>
      if obj.name = x.name ∧ info.size ≤ i ∧ i < info.size + info.usize ∧ i < UInt32.size then
        scanFill? loads x info (ScalarMask.usize i info m) next
      else none
    | .let d (.dec y 1 true false none next) =>
      if loads ∧ (unpack? x d).map FVarId.name = some y.name then scanFill? loads x info m next else none
    | .let d next =>
      if loads ∧ (unpack? x d).isSome then scanFill? loads x info m next else none
    | _ => none

end

/-- Every accepted prefix gives an initialization path, including the precise
operand of each tagged decrement. -/
theorem scanFill?_sound (loads : Bool) (x : FVarId) (info : CtorInfo) (m : ScalarMask)
    (code tail : Code .impure) (h : scanFill? loads x info m code = some tail) :
    FillPath loads x info tail m code := by
  unfold scanFill? at h
  split at h
  · cases h
    exact .done (by assumption)
  split at h
  · rename_i obj w k y ty next
    split at h
    · rename_i ok
      obtain ⟨eq, _, _, fit, aligned⟩ := ok
      have : obj = x := by cases obj; cases x; simp_all
      subst obj
      exact .scalar fit aligned (scanFill?_sound loads x info _ next tail h)
    · cases h
  · rename_i obj i y next
    split at h
    · rename_i ok
      obtain ⟨eq, _, _, fit⟩ := ok
      have : obj = x := by cases obj; cases x; simp_all
      subst obj
      exact .usize fit (scanFill?_sound loads x info _ next tail h)
    · cases h
  · rename_i d y next
    split at h
    · rename_i ok
      obtain ⟨z, found, eq⟩ := Option.map_eq_some_iff.mp ok.2
      have : z = y := by cases z; cases y; simp_all
      subst z
      obtain ⟨shape, typed, fresh, source⟩ := unpack?_sound found
      exact .unbox ok.1 shape typed fresh source (.inr rfl)
        (scanFill?_sound loads x info _ next tail h)
    · cases h
  · rename_i d next _
    split at h
    · rename_i ok
      obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp ok.2
      obtain ⟨shape, typed, fresh, source⟩ := unpack?_sound found
      exact .unbox ok.1 shape typed fresh source (.inl rfl)
        (scanFill?_sound loads x info _ next tail h)
    · cases h
  · cases h

/-- The scan for profiles supporting only consecutive stores. -/
def fill? (x : FVarId) (info : CtorInfo) (m : ScalarMask) (code : Code .impure) :
    Option (Code .impure) :=
  scanFill? false x info m code

/-- A completed scan without unboxes supplies all consecutive stores. -/
theorem fill?_sound (x : FVarId) (info : CtorInfo) (m : ScalarMask)
    (code tail : Code .impure) (h : fill? x info m code = some tail) :
    FillChain x info tail m code :=
  (scanFill?_sound false x info m code tail h).consecutive

/-- The continuation of a wide constructor whose setters cover every full word,
with optional unboxing between stores. -/
def afterFill? (loads : Bool) (d : LetDecl .impure) (rest : Code .impure) : Option (Code .impure) :=
  match d.value with
  | .ctor info args =>
    if smallCheck (.ctor info args) then none
    else scanFill? loads d.fvarId info (.initial info.ssize) rest
  | _ => none

/-- The continuation of a wide constructor with a consecutive setter prefix. -/
def filled? (d : LetDecl .impure) (rest : Code .impure) : Option (Code .impure) :=
  afterFill? false d rest

end CertiLean.CompCert.V318.Concrete.Runtime.RouteWitness
