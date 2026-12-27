/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Values

/-!
# `Values.cases` where the checker state determines the scrutinee

`Values.cases` takes the premise `AltValue`: the value of the scrutinee has the representation of
the alternative that runs. The checker state discharges it in the following cases, proved here
without the premise:

* `Values.cases_default`: the default alternative, after which `refineAlt` keeps the state.
* `Values.cases_of_scalar`: the record of the scrutinee has kind `scalar`, so `refineAlt` records
  only the tag (`known?`).
* `Values.cases_of_ctor`: the record of the scrutinee already knows the constructor of the
  alternative, a constructor with fields; `VarHolds.ctor` gives `CtorAt`.

`CtorAt.caseTag?_eq`: the case tag of a value with the representation of a constructor `info` in
the counted state is `info.cidx`, so with a record that knows `info` the counted run of `cases`
selects only alternatives of tag `info.cidx`.

Not derived: `AltValue` for a constructor alternative when the scrutinee has a record that is not
`scalar` and does not know the constructor. The tag that the counted run selects by is the tag of
the cell, but `CtorAt` also fixes the numbers of object fields, `USize` fields and scalar bytes;
these need the representation of the source type, which no invariant of the library states.
`tests/CertiLeanTest/Ownership/CasesKnown.lean` has a cell whose tag selects an alternative of
another layout, after which `Values` fails.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

variable {byteOrder : ByteOrder}

/-- `cases x` in the default alternative: `Values` holds for `refineAlt state x alt`. -/
theorem Values.cases_default {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) (discr : FVarId) (code : Code .impure) :
    Values byteOrder (refineAlt state discr (.default code)) logical counted :=
  h.cases discr _ fun _ _ => trivial

/-- `cases x` where the record `var` of `x` has kind `scalar`: `Values` holds for
`refineAlt state x alt` in every alternative `alt`. -/
theorem Values.cases_of_scalar {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {discr : FVarId} {var : Var}
    (hget : state.get? discr = some var) (hkind : var.kind = .scalar) (alt : Alt .impure) :
    Values byteOrder (refineAlt state discr alt) logical counted := by
  cases alt with
  | ctorAlt info code hpu =>
      have hscalar : (var.kind == .scalar) = true := by rw [hkind]; rfl
      simp only [refineAlt, hget, hscalar, ↓reduceIte]
      exact h.set_same hget rfl rfl rfl rfl
  | default code => exact h
  | alt _ _ _ hpu => nomatch hpu

/-- `cases x` in the alternative of a constructor `info` with fields, where the record `var` of
`x` already knows `info`: `Values` holds for `refineAlt state x alt`. -/
theorem Values.cases_of_ctor {state : Ownership.State} {logical counted : Runtime.State}
    (h : Values byteOrder state logical counted) {discr : FVarId} {var : Var}
    (hget : state.get? discr = some var) {info : CtorInfo} (hctor : var.ctor? = some info)
    (hisRef : info.isRef = true) (code : Code .impure) :
    Values byteOrder (refineAlt state discr (.ctorAlt info code)) logical counted :=
  h.cases discr _ fun value hread => by
    simp only [AltValue, hisRef, ↓reduceIte]
    exact (h (discr, var) (mem_of_get? hget) value hread).ctor info hctor hisRef

/-- The case tag `tag` that the counted state gives a value with the representation of the
constructor `info` is `info.cidx`. -/
theorem CtorAt.caseTag?_eq {counted : Runtime.State} {info : CtorInfo} {value : Runtime.Value}
    (h : CtorAt counted info value) {tag : Nat} (htag : value.caseTag? counted = some tag) :
    tag = info.cidx := by
  obtain ⟨address, rfl, -, hobject⟩ := h
  cases hlookup : counted.heap address with
  | none => simp [Value.caseTag?, hlookup] at htag
  | some object =>
      simp only [Value.caseTag?, hlookup, Option.map_some, Option.some.injEq] at htag
      rw [← htag]
      exact (hobject object hlookup).1

end CertiLean.Source.Ownership.Invariant
