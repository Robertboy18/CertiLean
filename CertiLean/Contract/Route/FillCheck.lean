/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.JoinFill

/-!
# Checking the stores of a newly allocated constructor

The same scan handles consecutive stores and stores interleaved with scalar unboxes.
The second form requires the runtime facts in `FillSupport`. The scanner never crosses
a general call or a decrement of a different operand. In a reuse branch `toJump?`
carries the initial writes to the shared join, using the same slot checks.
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

/-- An unbox must use a distinct operand and preserve both it and the pending
local. Heap-backed unboxes also need disjoint payload layouts. -/
private def unpack? (boxes : Bool) (x : FVarId) (info : CtorInfo) (d : LetDecl .impure) :
    Option FVarId :=
  match d.value with
  | .unbox y =>
      if x.name ≠ y.name ∧ unpackType boxes info d.type ∧ x.name ≠ d.fvarId.name ∧
          y.name ≠ d.fvarId.name then
        some y
      else none
  | _ => none

/-- A successful check identifies both the unboxed operand and the two locals
whose values the assignment leaves unchanged. -/
private theorem unpack?_sound {boxes : Bool} {x y : FVarId} {info : CtorInfo}
    {d : LetDecl .impure}
    (found : unpack? boxes x info d = some y) :
    d.value = .unbox y ∧ unpackType boxes info d.type = true ∧
      x.name ≠ d.fvarId.name ∧ y.name ≠ d.fvarId.name := by
  unfold unpack? at found
  split at found
  · split at found
    · cases found
      exact ⟨by assumption, (And.right ‹_ ∧ _›)⟩
    · cases found
  · cases found

/-- Aligned access inside the scalar area of the pending constructor. -/
private abbrev fitsScalar (x : FVarId) (info : CtorInfo) (obj : FVarId) (w k : Nat)
    (ty : Expr) : Prop :=
  obj.name = x.name ∧ w = info.size + info.usize ∧
    k + (CertiLean.scalarByteWidth? ty).getD 0 ≤ info.ssize ∧ 8 * w + k < UInt32.size ∧
    Int.ofNat (8 + 8 * w + k) % ScalarSetRuntimeLayer.storeAlignment ty = 0

/-- A full machine word after the object fields and before the packed scalar area. -/
private abbrev fitsWord (x : FVarId) (info : CtorInfo) (obj : FVarId) (i : Nat) : Prop :=
  obj.name = x.name ∧ info.size ≤ i ∧ i < info.size + info.usize ∧ i < UInt32.size

/-- The initialized slots at a unary jump after consecutive stores to `x`. The
argument must be the pending object and the jump must enter the chosen join. -/
@[no_expose] def toJump? (target x : FVarId) (info : CtorInfo) (m : ScalarMask)
    (code : Code .impure) : Option ScalarMask :=
  match code with
  | .sset obj w k _ ty next =>
    if fitsScalar x info obj w k ty then
      toJump? target x info (ScalarMask.scalar k ty info m) next
    else none
  | .uset obj i _ next =>
    if fitsWord x info obj i then
      toJump? target x info (ScalarMask.usize i info m) next
    else none
  | .jmp j ⟨[.fvar y]⟩ => if j == target && y == x then some m else none
  | _ => none

/-- Stop as soon as every slot is readable. Only aligned, in-range writes to the
fresh local set bits in the mask. An unpack, when enabled, leaves the mask untouched. -/
@[no_expose] def scanFill? (loads : Bool) (x : FVarId) (info : CtorInfo) (m : ScalarMask)
    (code : Code .impure) (boxes : Bool := false) : Option (Code .impure) :=
  if m.covers info.usize info.ssize then some code else
    match code with
    | .sset obj w k _ ty next =>
      if fitsScalar x info obj w k ty then
        scanFill? loads x info (ScalarMask.scalar k ty info m) next boxes
      else none
    | .uset obj i _ next =>
      if fitsWord x info obj i then
        scanFill? loads x info (ScalarMask.usize i info m) next boxes
      else none
    | .let d (.dec y 1 _ false none next) =>
      if loads ∧ (unpack? boxes x info d).map FVarId.name = some y.name then
        scanFill? loads x info m next boxes
      else none
    | .let d next =>
      if loads ∧ (unpack? boxes x info d).isSome then scanFill? loads x info m next boxes else none
    | _ => none

end

/-- The stores recognized by `toJump?` lead to exactly the claimed jump and mask. -/
theorem toJump?_sound (target x : FVarId) (info : CtorInfo) (m : ScalarMask)
    (code : Code .impure) {after : ScalarMask} (h : toJump? target x info m code = some after) :
    FillPrefix x info after (.jmp target #[.fvar x]) m code := by
  unfold toJump? at h
  split at h
  · rename_i obj w k y ty next
    split at h
    · rename_i ok
      obtain ⟨eq, _, _, fit, aligned⟩ := ok
      have : obj = x := by cases obj; cases x; simp_all
      subst obj
      exact .scalar fit aligned (toJump?_sound target x info _ next h)
    · cases h
  · rename_i obj i y next
    split at h
    · rename_i ok
      obtain ⟨eq, _, _, fit⟩ := ok
      have : obj = x := by cases obj; cases x; simp_all
      subst obj
      exact .usize fit (toJump?_sound target x info _ next h)
    · cases h
  · split at h
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      cases h
      exact .done
    · cases h
  · cases h

/-- Every accepted prefix gives an initialization path, including the precise
operand of each checked decrement. -/
theorem scanFill?_sound (loads : Bool) (x : FVarId) (info : CtorInfo) (m : ScalarMask)
    (code tail : Code .impure) {boxes : Bool} (h : scanFill? loads x info m code boxes = some tail) :
    FillPath loads x info tail m code boxes := by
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
  · rename_i d y check next
    split at h
    · rename_i ok
      obtain ⟨z, found, eq⟩ := Option.map_eq_some_iff.mp ok.2
      have : z = y := by cases z; cases y; simp_all
      subst z
      obtain ⟨shape, typed, fresh, source⟩ := unpack?_sound found
      exact .unbox ok.1 shape typed fresh source (.inr ⟨check, rfl⟩)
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
def afterFill? (loads : Bool) (d : LetDecl .impure) (rest : Code .impure)
    (boxes : Bool := false) : Option (Code .impure) :=
  match d.value with
  | .ctor info args =>
    if smallCheck (.ctor info args) then none
    else scanFill? loads d.fvarId info (.initial info.ssize) rest boxes
  | _ => none

/-- The continuation of a wide constructor with a consecutive setter prefix. -/
def filled? (d : LetDecl .impure) (rest : Code .impure) : Option (Code .impure) :=
  afterFill? false d rest

end CertiLean.CompCert.V318.Concrete.Runtime.RouteWitness
