/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing

/-!
# The distinctness checks of `Closing.Input.check` over the names themselves

`Closing.Input.namesCheck` and `Closing.Input.localNamesCheck` decide that a list of names has no
duplicate through numbers: `natNodupCheck` of the `Clight.Positive.toNat` of the Clight identifiers
and of the `stringNat` of the C names of the local table. Those numbers are as large as the names
are long (`sourceIdentifier` appends eight bits per byte; `stringNat` is a base-256 number with
one digit per byte), which is no cost for Lean's kernel (GMP) but is for a computation over unary
naturals. This module
decides the same two facts over the names themselves (`decide` of `List.Nodup`: binary
`Clight.Positive` and the comparisons of the byte lists of the C names, no number) and proves the two
forms equal:

* `natNodupCheck_map_eq_decide`: at an injective numbering, `natNodupCheck` of the numbers is
  `decide` of `List.Nodup` of the members (every list, every type);
* `bytesNat_injective` and `stringNat_injective`: `stringNat` is injective;
* `namesCheck_eq` and `localNamesCheck_eq`: the two checks of every `Closing.Input` are the
  decisions over the names;
* `decide_nodup_map`: at an injective function, the decision of `List.Nodup` of the images is that
  of the members (every list, every type);
* `Closing.Input.checkWithoutNumbers` and `checkWithoutNumbers_eq`: `Closing.Input.check` with the
  two decisions in place of the two checks, the C names compared as the lists of their UTF-8 bytes
  (`EmitC.Utf8.bytes`, so the decision compares lists of bytes and never two strings), equal to it at
  every input and fragment, so a check that calls it (`EntryCheck.check`) keeps its meaning and its
  soundness proof (a rewrite by `checkWithoutNumbers_eq`).

The comparisons of LCNF names (the `FVarId`s of `lexicalCheckBody` and `State.write`, by index into
one table) are `CertiLeanTest.EndToEnd.NameIndex`. No premise but the hypotheses stated.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NameIndex

open CertiLean.CompCert.V318
open Closing (bytesNat stringNat)

/-- **`natNodupCheck` at an injective numbering (every list).** For an injective `f`,
`natNodupCheck` of the numbers that `f` gives the members of `values` is the decision of
`List.Nodup` of the members themselves. -/
theorem natNodupCheck_map_eq_decide {α : Type _} [DecidableEq α] {f : α → Nat}
    (injective : Function.Injective f) :
    ∀ values : List α, natNodupCheck (values.map f) = decide values.Nodup
  | [] => by simp [natNodupCheck]
  | value :: values => by
      have member : (values.map f).any (Nat.beq (f value)) = decide (value ∈ values) := by
        rw [Bool.eq_iff_iff]
        simp only [List.any_map, List.any_eq_true, Function.comp_apply, Nat.beq_eq,
          injective.eq_iff, decide_eq_true_eq]
        exact ⟨fun ⟨_, mem, same⟩ => same ▸ mem, fun mem => ⟨value, mem, rfl⟩⟩
      simp only [List.map_cons, natNodupCheck, member, natNodupCheck_map_eq_decide injective values,
        List.nodup_cons, Bool.decide_and, decide_not]

/-- **`List.Nodup` of the images at an injective function (every list).** For an injective `f`, the
decision of `List.Nodup` of the images of the members of `values` is that of the members. -/
theorem decide_nodup_map {α β : Type _} [DecidableEq α] [DecidableEq β] {f : α → β}
    (injective : Function.Injective f) (values : List α) :
    decide (values.map f).Nodup = decide values.Nodup := by
  simp only [List.Nodup, List.pairwise_map, ne_eq, injective.eq_iff]

/-- `bytesNat` is positive (its leading digit is 1). -/
theorem bytesNat_pos : ∀ bytes : List UInt8, 0 < bytesNat bytes
  | [] => Nat.one_pos
  | byte :: bytes => Nat.lt_add_right byte.toNat (Nat.mul_pos (bytesNat_pos bytes) (by decide))

private theorem one_lt_bytesNat_cons (byte : UInt8) (bytes : List UInt8) :
    1 < bytesNat (byte :: bytes) :=
  Nat.lt_add_right byte.toNat (Nat.lt_of_lt_of_le (show 1 < 1 * 256 by decide)
    (Nat.mul_le_mul_right 256 (bytesNat_pos bytes)))

/-- **`bytesNat` is injective.** Two byte lists with the same base-256 number are equal. -/
theorem bytesNat_injective : Function.Injective bytesNat
  | [], [], _ => rfl
  | [], byte :: bytes, same => (Nat.ne_of_lt (one_lt_bytesNat_cons byte bytes) same).elim
  | byte :: bytes, [], same => (Nat.ne_of_lt (one_lt_bytesNat_cons byte bytes) same.symm).elim
  | left :: lefts, right :: rights, same => by
      simp only [bytesNat] at same
      have heads := congrArg (· % 256) same
      simp only [Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (UInt8.toNat_lt left), Nat.mod_eq_of_lt (UInt8.toNat_lt right)] at heads
      have tails : bytesNat lefts = bytesNat rights := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 256)
        simpa +arith [heads] using same
      rw [UInt8.toNat_inj.mp heads, bytesNat_injective tails]

/-- **`stringNat` is injective.** Two strings with the same number have the same UTF-8 bytes, so
they are equal. -/
theorem stringNat_injective : Function.Injective stringNat := by
  intro left right same
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (bytesNat_injective same)))

/-- **`namesCheck` over the identifiers (every input).** The check that the parameters and
variables of the Clight function have distinct names is the decision of `List.Nodup` of the
identifiers themselves. -/
theorem namesCheck_eq (input : Closing.Input) :
    input.namesCheck =
      decide ((input.function.parameters ++ input.function.variables).map Prod.fst).Nodup :=
  natNodupCheck_map_eq_decide Clight.Positive.toNat_injective _

/-- **`localNamesCheck` over the C names (every input).** The check that the local table gives
distinct locals distinct C names is the decision of `List.Nodup` of the C names themselves. -/
theorem localNamesCheck_eq (input : Closing.Input) :
    input.localNamesCheck =
      decide ((localCNames input.resolved.internalized.locals).map Prod.snd).Nodup :=
  natNodupCheck_map_eq_decide stringNat_injective _

end NameIndex

namespace Closing.Input

open NameIndex

/-- `Closing.Input.check` at `fragment` with its distinctness checks `namesCheck` and
`localNamesCheck` as the decisions of `List.Nodup` of the names themselves (`namesCheck_eq`,
`localNamesCheck_eq`), the C names of the local table as the lists of their UTF-8 bytes
(`EmitC.Utf8.bytes`, `decide_nodup_map`): no number computed from a name and no comparison of two
strings. Equal to `Closing.Input.check` (`checkWithoutNumbers_eq`). -/
def checkWithoutNumbers (input : Input) (fragment : Fragment) : Bool :=
  input.isCode && fragment.accepts input.directContext input.code &&
    lexicalCheckBody input.code (input.parameters.map (·.fvarId)) input.code &&
    input.functionCheck && input.entryCheck &&
    decide ((input.function.parameters ++ input.function.variables).map Prod.fst).Nodup &&
    decide (((localCNames input.resolved.internalized.locals).map Prod.snd).map EmitC.Utf8.bytes).Nodup

/-- **The check without numbers is the check (every input and fragment).** -/
theorem checkWithoutNumbers_eq (input : Input) (fragment : Fragment) :
    input.checkWithoutNumbers fragment = input.check fragment := by
  rw [checkWithoutNumbers, check, namesCheck_eq, localNamesCheck_eq,
    decide_nodup_map fun _ _ same => EmitC.Utf8.bytes_inj.mp same]

end Closing.Input

end CertiLean.EndToEnd
