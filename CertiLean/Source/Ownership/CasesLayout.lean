/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Ownership.SelectAlt
public import CertiLean.Source.Ownership.CasesKnown

import all Lean.Compiler.LCNF.Basic

/-!
# `AltValue` from the layouts of the constructors of a type

`AltValue` is the premise of `Values.cases` and the fit of `CasesFit` in the lifts: the value of
the scrutinee of `cases` has the representation of the alternative that runs. `CasesKnown`
derives it where the checker state determines the scrutinee. Here it comes from the type of the
scrutinee instead, for every program and every state:

* `LayoutAt layouts typeName counted value`: a heap reference among the value is below the next
  address of `counted`, and at its case tag the value has the representation of the constructor
  of that tag in the table `layouts typeName` (a cell of its layout, or no heap reference for a
  constructor without fields).
* `altsLayout layouts typeName alts`: every constructor alternative of `alts` has the layout
  (`sameLayout`) of the constructor of its tag in `layouts typeName`. This is a check.
* `AltValue.ofLayout`: with both, `AltValue` holds at every constructor alternative whose tag is
  the tag of the value, and at the default alternative. This is the fit premise of `CasesFit`
  at `cases`, which gets the tag of a selected constructor alternative.
* `AltValue.ofLayout_select`: the same at every alternative of the code that the tag selects,
  without that tag, when alternatives of equal code are equal (`CodesDistinct`).
  `selectAlt?_alt` (module `SelectAlt`) gives the alternative that the tag selects.
* `LayoutsHold layouts types state`: the variables of `types` hold values with the layouts of
  their types. `AltValue.ofLayoutsHold` gives the fit of `CasesFit` at `cases` from it.
  `LayoutsHold.kept` keeps it through a step that keeps the layouts (`LayoutsKept`: the next
  address does not decrease, and every cell below the old next address that the new heap holds
  was there with the same tag and field counts, `ShapeKept`). `LayoutsKept.refl` and
  `LayoutsKept.trans` compose such steps.

Not derived here: `LayoutAt` of the scrutinee at each `cases` of a run. It needs the source types
of the variables, which the types of impure LCNF do not keep.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

/-- `sameLayout info info'`: the constructors `info` and `info'` have the same tag and the same
numbers of object fields, `USize` fields and scalar bytes, so a cell of one has the layout of the
other (`CtorAt`). -/
def sameLayout (info info' : CtorInfo) : Bool :=
  info.cidx == info'.cidx && info.size == info'.size && info.usize == info'.usize &&
    info.ssize == info'.ssize

/-- `LayoutAt layouts typeName counted value`: a heap reference `value` is below the next address
of `counted`, and every case tag of `value` in `counted` is the tag of a constructor of
`layouts typeName` whose representation `value` has: a pointer to a present cell of its layout
(`CtorAt`) for a constructor with fields, no heap reference for a constructor without fields. -/
def LayoutAt (layouts : Name → Nat → Option CtorInfo) (typeName : Name)
    (counted : Runtime.State) (value : Runtime.Value) : Prop :=
  (∀ address, value = .heap address → address < counted.next) ∧
    ∀ tag, value.caseTag? counted = some tag → ∃ info, layouts typeName tag = some info ∧
      if info.isRef then CtorAt counted info value else ∀ address, value ≠ .heap address

/-- `altsLayout layouts typeName alts`: every constructor alternative of `alts` has the layout of
the constructor of its tag in `layouts typeName`. -/
def altsLayout (layouts : Name → Nat → Option CtorInfo) (typeName : Name)
    (alts : List (Alt .impure)) : Bool :=
  alts.all fun alt => match alt with
    | .ctorAlt info _ _ => match layouts typeName info.cidx with
      | some info' => sameLayout info info'
      | none => false
    | _ => true

/-- A cell of the layout of a constructor has the layout of every constructor of the same layout
(`sameLayout`). -/
theorem CtorAt.sameLayout {counted : Runtime.State} {info info' : CtorInfo}
    {value : Runtime.Value} (hsame : sameLayout info info' = true)
    (h : CtorAt counted info' value) : CtorAt counted info value := by
  simp only [Invariant.sameLayout, Bool.and_eq_true, beq_iff_eq] at hsame
  obtain ⟨⟨⟨hcidx, hsize⟩, husize⟩, hssize⟩ := hsame
  obtain ⟨address, hvalue, hlt, hobject⟩ := h
  refine ⟨address, hvalue, hlt, fun object hlookup => ?_⟩
  rw [hcidx, hsize, husize, hssize]
  exact hobject object hlookup

/-- `AltValue` from the layouts of the type of the scrutinee: for every value of `LayoutAt
layouts typeName` and every alternatives that pass `altsLayout layouts typeName`, `AltValue`
holds at each alternative whose tag (`hcidx`, for a constructor alternative) is a case tag of the
value. For every program and every state. -/
theorem AltValue.ofLayout {layouts : Name → Nat → Option CtorInfo} {typeName : Name}
    {counted : Runtime.State} {value : Runtime.Value} {alts : List (Alt .impure)}
    (hlayout : LayoutAt layouts typeName counted value)
    (halts : altsLayout layouts typeName alts = true) {alt : Alt .impure} (hmem : alt ∈ alts)
    {tag : Nat} (htag : value.caseTag? counted = some tag)
    (hcidx : ∀ info code h, alt = .ctorAlt info code h → info.cidx = tag) :
    AltValue counted alt value := by
  cases alt with
  | default => trivial
  | alt _ _ _ h => nomatch h
  | ctorAlt info code h =>
      have hc := hcidx info code h rfl
      obtain ⟨info', hlook, hrep⟩ := hlayout.2 tag htag
      have hcheck := List.all_eq_true.mp halts _ hmem
      simp only [hc, hlook] at hcheck
      have hsame := hcheck
      simp only [Invariant.sameLayout, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨_, hsize⟩, husize⟩, hssize⟩ := hcheck
      have hisRef : info.isRef = info'.isRef := by
        simp only [CtorInfo.isRef, hsize, husize, hssize]
      simp only [AltValue, hisRef]
      split
      · next href =>
          simp only [href, ↓reduceIte] at hrep
          exact CtorAt.sameLayout hsame hrep
      · next href =>
          simpa only [href, Bool.false_eq_true, ↓reduceIte] using hrep

/-- `CodesDistinct alts`: alternatives of `alts` with the same code are the same alternative.
With it, `AltValue` from the layouts needs no tag of the alternative
(`AltValue.ofLayout_select`). -/
def CodesDistinct (alts : List (Alt .impure)) : Prop :=
  ∀ a ∈ alts, ∀ b ∈ alts, a.getCode = b.getCode → a = b

/-- `AltValue` at the alternatives of the code that the tag of the value selects: from `LayoutAt`
of the value, `altsLayout` of the alternatives and `CodesDistinct`. For every program and every
state. -/
theorem AltValue.ofLayout_select {layouts : Name → Nat → Option CtorInfo} {typeName : Name}
    {counted : Runtime.State} {value : Runtime.Value} {alts : List (Alt .impure)}
    (hlayout : LayoutAt layouts typeName counted value)
    (halts : altsLayout layouts typeName alts = true) (hdistinct : CodesDistinct alts)
    {alt : Alt .impure} (hmem : alt ∈ alts) {tag : Nat}
    (htag : value.caseTag? counted = some tag) (hselect : selectAlt? tag alts = some alt.getCode) :
    AltValue counted alt value := by
  obtain ⟨alt', hmem', hcode, hcidx⟩ := selectAlt?_alt hselect
  obtain rfl := hdistinct alt' hmem' alt hmem hcode
  exact AltValue.ofLayout hlayout halts hmem' htag fun info code _ heq => hcidx info code heq


/-- `LayoutsHold layouts types state`: every variable `x` with `(x, typeName) ∈ types` holds in
`state` a value with the layout of `typeName`. -/
def LayoutsHold (layouts : Name → Nat → Option CtorInfo) (types : List (FVarId × Name))
    (state : Runtime.State) : Prop :=
  ∀ x typeName value, (x, typeName) ∈ types → state.read x = some value →
    LayoutAt layouts typeName state value

/-- The fit premise of `CasesFit` at `cases cs` with `AltValue`, from `LayoutsHold` at a type of
the scrutinee and `altsLayout` of the alternatives at that type. For every program and every
state. -/
theorem AltValue.ofLayoutsHold {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {state : Runtime.State} {cs : Cases .impure} {typeName : Name}
    (hheld : LayoutsHold layouts types state) (htype : (cs.discr, typeName) ∈ types)
    (halts : altsLayout layouts typeName cs.alts.toList = true) :
    ∀ alt ∈ cs.alts.toList, ∀ value tag, state.read cs.discr = some value →
      value.caseTag? state = some tag → selectAlt? tag cs.alts.toList = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) → AltValue state alt value :=
  fun _ hmem _ _ hread htag _ hcidx =>
    AltValue.ofLayout (hheld _ _ _ htype hread) halts hmem htag
      fun info code _ heq => hcidx info code heq


/-- `ShapeKept object object'`: `object'` has the header tag of `object` and, where `object` has a
constructor payload, a constructor payload with the same numbers of object fields, `USize` fields
and scalar bytes. -/
def ShapeKept (object object' : HeapObject) : Prop :=
  object'.header.tag = object.header.tag ∧ ∀ objectFields usizeFields scalarBytes,
    object.payload = .constructor objectFields usizeFields scalarBytes →
      ∃ objectFields' usizeFields' scalarBytes',
        object'.payload = .constructor objectFields' usizeFields' scalarBytes' ∧
          objectFields'.length = objectFields.length ∧ usizeFields'.length = usizeFields.length ∧
            scalarBytes'.length = scalarBytes.length

/-- Every cell keeps the shape of itself. -/
theorem ShapeKept.refl (object : HeapObject) : ShapeKept object object :=
  ⟨rfl, fun objectFields usizeFields scalarBytes h =>
    ⟨objectFields, usizeFields, scalarBytes, h, rfl, rfl, rfl⟩⟩

/-- Two changes that keep the shape of a cell keep it together. -/
theorem ShapeKept.trans {object object' object'' : HeapObject} (h : ShapeKept object object')
    (h' : ShapeKept object' object'') : ShapeKept object object'' := by
  refine ⟨h'.1.trans h.1, fun objectFields usizeFields scalarBytes hpayload => ?_⟩
  obtain ⟨o, u, b, hpayload', ho, hu, hb⟩ := h.2 objectFields usizeFields scalarBytes hpayload
  obtain ⟨o', u', b', hpayload'', ho', hu', hb'⟩ := h'.2 o u b hpayload'
  exact ⟨o', u', b', hpayload'', ho'.trans ho, hu'.trans hu, hb'.trans hb⟩

/-- `LayoutsKept state state'`: a step from `state` to `state'` keeps the layouts: the next
address does not decrease, and every cell of `state'` below the next address of `state` is a
cell of `state` at the same address with its shape (`ShapeKept`). It keeps every constructor
layout (`LayoutsKept.ctorAt`) and every case tag of a value below the next address
(`LayoutsKept.caseTag`). -/
def LayoutsKept (state state' : Runtime.State) : Prop :=
  state.next ≤ state'.next ∧ ∀ address, address < state.next → ∀ object',
    state'.heap address = some object' → ∃ object, state.heap address = some object ∧
      ShapeKept object object'

/-- Every state keeps the layouts of itself. -/
theorem LayoutsKept.refl (state : Runtime.State) : LayoutsKept state state :=
  ⟨Nat.le_refl _, fun _ _ object' h => ⟨object', h, ShapeKept.refl object'⟩⟩

/-- Two steps that keep the layouts keep them together. -/
theorem LayoutsKept.trans {state state' state'' : Runtime.State} (h : LayoutsKept state state')
    (h' : LayoutsKept state' state'') : LayoutsKept state state'' := by
  refine ⟨Nat.le_trans h.1 h'.1, fun address hlt object'' hlookup'' => ?_⟩
  obtain ⟨object', hlookup', hshape'⟩ :=
    h'.2 address (Nat.lt_of_lt_of_le hlt h.1) object'' hlookup''
  obtain ⟨object, hlookup, hshape⟩ := h.2 address hlt object' hlookup'
  exact ⟨object, hlookup, hshape.trans hshape'⟩

/-- A step that keeps the layouts keeps every constructor layout (`CtorAt`). -/
theorem LayoutsKept.ctorAt {state state' : Runtime.State} {info : CtorInfo}
    {value : Runtime.Value} (hkept : LayoutsKept state state') (h : CtorAt state info value) :
    CtorAt state' info value := by
  obtain ⟨address, hvalue, hlt, hobject⟩ := h
  refine ⟨address, hvalue, Nat.lt_of_lt_of_le hlt hkept.1, fun object' hlookup' => ?_⟩
  obtain ⟨object, hlookup, hshape⟩ := hkept.2 address hlt object' hlookup'
  obtain ⟨htag, objectFields, usizeFields, scalarBytes, hpayload, ho, hu, hb⟩ :=
    hobject object hlookup
  obtain ⟨o, u, b, hpayload', ho', hu', hb'⟩ := hshape.2 _ _ _ hpayload
  exact ⟨hshape.1.trans htag, o, u, b, hpayload', ho'.trans ho, hu'.trans hu, hb'.trans hb⟩

/-- A step that keeps the layouts keeps the case tag of every value whose heap reference is
below the old next address. -/
theorem LayoutsKept.caseTag {state state' : Runtime.State} {value : Runtime.Value} {tag : Nat}
    (hkept : LayoutsKept state state')
    (hbelow : ∀ address, value = .heap address → address < state.next)
    (htag : value.caseTag? state' = some tag) : value.caseTag? state = some tag := by
  cases value with
  | tagged _ => exact htag
  | scalar _ => exact htag
  | heap address =>
      simp only [Value.caseTag?] at htag ⊢
      cases hlookup' : state'.heap address with
      | none => simp [hlookup'] at htag
      | some object' =>
          obtain ⟨object, hlookup, hshape⟩ := hkept.2 address (hbelow address rfl) object' hlookup'
          rw [hlookup', Option.map_some, Option.some.injEq] at htag
          rw [hlookup, Option.map_some, Option.some.injEq, ← hshape.1]
          exact htag

/-- `LayoutAt` survives a step that keeps the layouts. -/
theorem LayoutAt.kept {layouts : Name → Nat → Option CtorInfo} {typeName : Name}
    {state state' : Runtime.State} {value : Runtime.Value}
    (hkept : LayoutsKept state state') (h : LayoutAt layouts typeName state value) :
    LayoutAt layouts typeName state' value := by
  refine ⟨fun address hvalue => Nat.lt_of_lt_of_le (h.1 address hvalue) hkept.1,
    fun tag htag => ?_⟩
  obtain ⟨info, hinfo, hrep⟩ := h.2 tag (hkept.caseTag h.1 htag)
  refine ⟨info, hinfo, ?_⟩
  split
  · next href =>
      simp only [href, ↓reduceIte] at hrep
      exact hkept.ctorAt hrep
  · next href =>
      simpa only [href, Bool.false_eq_true, ↓reduceIte] using hrep

/-- `LayoutsHold` survives a step that keeps the layouts and the values of the variables of
`types`. -/
theorem LayoutsHold.kept {layouts : Name → Nat → Option CtorInfo}
    {types : List (FVarId × Name)} {state state' : Runtime.State}
    (hkept : LayoutsKept state state')
    (hreads : ∀ x typeName, (x, typeName) ∈ types → state'.read x = state.read x)
    (h : LayoutsHold layouts types state) : LayoutsHold layouts types state' :=
  fun x typeName value hmem hread =>
    LayoutAt.kept hkept (h x typeName value hmem ((hreads x typeName hmem).symm.trans hread))

end CertiLean.Source.Ownership.Invariant
