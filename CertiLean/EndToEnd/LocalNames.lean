/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Rename
public import CertiLean.Runtime.Lowering.LP64Names

/-!
# Functions with their names as arguments

Lean's emitter names every local variable of a C file `v_` followed by the mangled binder name
(`Lean.Compiler.LCNF.EmitM`), and numbers the binders over all functions of the file. So a function
has other local names in the C file of its module than in a file with a part of the module, and its
two versions are one function applied to two lists of names.

* `Ident.isLocal`: the identifier has the form of a local variable, `v_…`
  (`Ident.isLocal_sourceIdentifier`). The names of functions and constants that Lean mangles start with
  `l_` or `lp_`.
* `Renaming.OnlyLocals`: the renaming moves only such names.
* `Renaming.between names others`: a renaming that gives the names of the first list those of the
  second one, in order (`Renaming.map_between`), when each list has distinct names. It moves only
  local names when both lists have only such names (`Renaming.onlyLocals_between`).
* `Function.Template`: a function with its names as arguments. With other local names it is the
  function with its local names renamed (`Function.Template.renameLocals_between`), so the kernel
  compares the two versions of a function without computing a renaming.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Clight

/-- Whether the binary digits of `name` start with those of `start`, the highest digit first. -/
def Positive.startsWith : (name start : Positive) → Bool
  | .one, start => decide (Positive.one = start)
  | .bit0 rest, start => decide (Positive.bit0 rest = start) || rest.startsWith start
  | .bit1 rest, start => decide (Positive.bit1 rest = start) || rest.startsWith start

/-- The digits of `name` start with those of `start` exactly when `start` is a quotient of `name` by a power
of two. -/
theorem Positive.startsWith_iff (name start : Positive) :
    name.startsWith start = true ↔ ∃ count, name.toNat / 2 ^ count = start.toNat := by
  have step (name rest : Positive) (half : name.toNat / 2 = rest.toNat)
      (later : rest.startsWith start = true ↔ ∃ count, rest.toNat / 2 ^ count = start.toNat) :
      (decide (name = start) || rest.startsWith start) = true ↔
        ∃ count, name.toNat / 2 ^ count = start.toNat := by
    rw [Bool.or_eq_true, decide_eq_true_eq, later]
    constructor
    · rintro (rfl | ⟨count, equal⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨count + 1, by rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, half, equal]⟩
    · rintro ⟨count, equal⟩
      cases count with
      | zero => exact .inl (Positive.toNat_injective (by simpa using equal))
      | succ count =>
        exact .inr ⟨count, by rw [← half, Nat.div_div_eq_div_mul, ← Nat.pow_succ', equal]⟩
  induction name with
  | one =>
    simp only [Positive.startsWith, decide_eq_true_eq, Positive.toNat]
    constructor
    · rintro rfl
      exact ⟨0, rfl⟩
    · rintro ⟨count, equal⟩
      cases count with
      | zero => exact Positive.toNat_injective (by simpa [Positive.toNat] using equal)
      | succ count =>
        rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _))] at equal
        exact absurd equal.symm (Nat.ne_of_gt start.toNat_pos)
  | bit0 rest later => exact step (.bit0 rest) rest (by simp only [Positive.toNat]; omega) later
  | bit1 rest later => exact step (.bit1 rest) rest (by simp only [Positive.toNat]; omega) later

/-- **Whether an identifier has the form of a local variable of Lean's C files**: it is the identifier of a
source name that starts with `v_` (`Ident.isLocal_sourceIdentifier`). -/
def Ident.isLocal (name : Ident) : Bool :=
  match name, EmitC.LP64ClightContext.sourceIdentifier "v_" with
  | .bit0 rest, .bit0 start => rest.startsWith start
  | _, _ => false

section SourceNames

open EmitC EmitC.LP64ClightContext

/-- The digits of appended bytes are the last ones. -/
theorem toNat_foldl_appendByte (start : Positive) (bytes : List UInt8) :
    (bytes.foldl appendByte start).toNat / 2 ^ (8 * bytes.length) = start.toNat := by
  induction bytes generalizing start with
  | nil => simp
  | cons byte bytes later =>
    have bound : byte.toNat < 256 := byte.toNat_lt
    rw [List.foldl_cons, List.length_cons, Nat.mul_succ, Nat.pow_add, ← Nat.div_div_eq_div_mul, later,
      toNat_appendByte]
    omega

/-- Two quotients of a number by powers of two are equal when they have equally many binary digits. -/
theorem quotients_eq {number left right bound : Nat} (low : bound ≤ number / 2 ^ left)
    (high : number / 2 ^ left < 2 * bound) (low' : bound ≤ number / 2 ^ right)
    (high' : number / 2 ^ right < 2 * bound) : number / 2 ^ left = number / 2 ^ right := by
  have less {first second : Nat} (order : first < second) :
      2 * (number / 2 ^ second) ≤ number / 2 ^ first := by
    obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_lt order
    rw [Nat.add_assoc, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.div_le_self (number / 2 ^ first) (2 ^ more)
    omega
  rcases Nat.lt_trichotomy left right with order | rfl | order
  · have := less order
    omega
  · rfl
  · have := less order
    omega

/-- **The identifier of a source name has the form of a local variable exactly when the name starts with
`v_`** (`Utf8.startsWith_eq`). The right side reads only the first two bytes of the name. -/
theorem Ident.isLocal_sourceIdentifier (name : String) :
    Ident.isLocal (sourceIdentifier name) = Utf8.startsWith name "v_" := by
  have same : Ident.isLocal (sourceIdentifier name) =
      ((Utf8.bytes name).foldl appendByte .one).startsWith
        ((Utf8.bytes "v_").foldl appendByte .one) := rfl
  have start : Utf8.bytes "v_" = [118, 95] := by decide +kernel
  have value : (([118, 95] : List UInt8).foldl appendByte .one).toNat = 95839 := by decide +kernel
  rw [Bool.eq_iff_iff, same, Positive.startsWith_iff, Utf8.startsWith, decide_eq_true_iff, eq_comm (b := Utf8.bytes "v_"),
    ← List.prefix_iff_eq_take, start]
  constructor
  · rintro ⟨count, equal⟩
    rw [value] at equal
    match bytes : Utf8.bytes name with
    | [] =>
      rw [bytes] at equal
      have := Nat.div_le_self (Positive.one.toNat) (2 ^ count)
      simp only [List.foldl_nil, Positive.toNat] at *
      omega
    | [first] =>
      rw [bytes, List.foldl_cons, List.foldl_nil] at equal
      have := Nat.div_le_self (appendByte .one first).toNat (2 ^ count)
      have bound : first.toNat < 256 := first.toNat_lt
      rw [equal, toNat_appendByte] at this
      simp only [Positive.toNat] at this
      omega
    | first :: second :: rest =>
      rw [bytes, List.foldl_cons, List.foldl_cons] at equal
      have whole := toNat_foldl_appendByte (appendByte (appendByte .one first) second) rest
      have bound : first.toNat < 256 := first.toNat_lt
      have bound' : second.toNat < 256 := second.toNat_lt
      have size : (appendByte (appendByte .one first) second).toNat =
          65536 + 256 * first.toNat + second.toNat := by
        rw [toNat_appendByte, toNat_appendByte]
        simp only [Positive.toNat]
        omega
      -- Both quotients have 17 binary digits.
      have both := quotients_eq (bound := 65536) (left := count) (right := 8 * rest.length)
        (number := (rest.foldl appendByte (appendByte (appendByte .one first) second)).toNat)
        (by omega) (by omega) (by omega) (by omega)
      rw [equal, whole, ← value] at both
      have names := foldl_appendByte_injective (a₁ := [118, 95]) (a₂ := [first, second])
        (Positive.toNat_injective both)
      exact names ▸ ⟨rest, rfl⟩
  · rintro ⟨rest, equal⟩
    exact ⟨8 * rest.length, by rw [← equal, List.foldl_append, toNat_foldl_appendByte]⟩

end SourceNames

namespace Renaming

/-- The renaming that exchanges two names. -/
def swap (first second : Ident) : Renaming where
  to name := if name = first then second else if name = second then first else name
  of name := if name = first then second else if name = second then first else name
  of_to name := by
    by_cases left : name = first
    · subst left
      by_cases same : second = name <;> simp [same]
    · by_cases right : name = second <;> simp [left, right]
  to_of name := by
    by_cases left : name = first
    · subst left
      by_cases same : second = name <;> simp [same]
    · by_cases right : name = second <;> simp [left, right]

/-- The exchange gives the first name the second one. -/
theorem swap_first (first second : Ident) : (swap first second).to first = second :=
  ite_eq_left rfl

/-- The exchange leaves every other name alone. -/
theorem swap_of_ne {first second name : Ident} (left : name ≠ first) (right : name ≠ second) :
    (swap first second).to name = name :=
  (ite_eq_right left).trans (ite_eq_right right)

/-- The renaming moves only names of the form of a local variable (`Ident.isLocal`). -/
def OnlyLocals (names : Renaming) : Prop :=
  ∀ name : Ident, name.isLocal = false → names.to name = name

/-- The renaming that changes no name moves only local names. -/
theorem OnlyLocals.refl : Renaming.refl.OnlyLocals := fun _ _ => rfl

/-- A renaming that moves only local names leaves the definitions of a program alone that defines no
such name. -/
theorem OnlyLocals.fixes {names : Renaming} (onlyLocals : names.OnlyLocals) {program : ProgramInput}
    (apart : ∀ entry ∈ program.definitions, Ident.isLocal entry.1 = false) : names.Fixes program :=
  fun entry member => onlyLocals entry.1 (apart entry member)

/-- A renaming that moves only local names gives a local name a local one. -/
theorem OnlyLocals.isLocal_to {names : Renaming} (onlyLocals : names.OnlyLocals) {name : Ident}
    (isLocal : name.isLocal = true) : (names.to name).isLocal = true := by
  cases image : (names.to name).isLocal with
  | true => rfl
  | false =>
    have same := names.to_inj.mp (onlyLocals _ image)
    rw [same, isLocal] at image
    cases image

/-- **The renaming that gives the names `names` the names `others`, in order.** It exchanges the
names one after another, so it is a bijection for all lists. -/
def between : List Ident → List Ident → Renaming
  | name :: names, other :: others =>
      (between names others).trans (swap ((between names others).to name) other)
  | _, _ => .refl

/-- `between names others` gives the names `names` the names `others` when each of the two lists has
distinct names. -/
theorem map_between : ∀ {names others : List Ident}, names.Nodup → others.Nodup →
    names.length = others.length → names.map (between names others).to = others
  | [], [], _, _, _ => rfl
  | name :: names, other :: others, nodup, distinct, length => by
    obtain ⟨new, nodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨apart, distinct⟩ := List.nodup_cons.mp distinct
    have later := map_between nodup distinct (Nat.succ.inj length)
    have tail : names.map (between (name :: names) (other :: others)).to =
        names.map (between names others).to := List.map_congr_left fun entry member => by
      have image := List.mem_map_of_mem (f := (between names others).to) member
      rw [later] at image
      exact swap_of_ne (fun same => new ((between names others).to_inj.mp same ▸ member))
        fun same => apart (same ▸ image)
    rw [List.map_cons, tail, later]
    exact congrArg (· :: others) (swap_first _ _)

/-- `between names others` moves only local names when both lists have only such names. -/
theorem onlyLocals_between : ∀ {names others : List Ident}, names.all Ident.isLocal = true →
    others.all Ident.isLocal = true → (between names others).OnlyLocals
  | [], _, _, _ | _ :: _, [], _, _ => .refl
  | name :: names, other :: others, left, right => fun query unnamed => by
    rw [List.all_cons, Bool.and_eq_true] at left right
    have later := onlyLocals_between left.2 right.2
    have kept : (between names others).to query = query := later query unnamed
    show (swap _ other).to ((between names others).to query) = query
    rw [kept]
    exact swap_of_ne (fun same => by rw [same, later.isLocal_to left.1] at unnamed; cases unnamed)
      fun same => by rw [same, right.1] at unnamed; cases unnamed

end Renaming

/-! ## Functions with their names as arguments -/

/-- **Clight functions with `arity` names as arguments.** -/
def Function.Abstracted : (arity : Nat) → Type
  | 0 => Function
  | arity + 1 => Ident → Abstracted arity

/-- The function with the names `names` as its arguments, and `Positive.one` for each one that is
missing. -/
def Function.Abstracted.apply : ∀ {arity : Nat}, Abstracted arity → List Ident → Function
  | 0, build, _ => build
  | _ + 1, build, [] => apply (build .one) []
  | _ + 1, build, name :: names => apply (build name) names

/-- Renaming the local names of `build names` by `other` gives `result` at the renamed names. -/
def Function.Abstracted.Renamed (other : Renaming) :
    (arity : Nat) → (build result : Abstracted arity) → Prop
  | 0, build, result => build.renameLocals other = result
  | arity + 1, build, result => ∀ name, Renamed other arity (build name) (result (other.to name))

/-- Renaming the local names of a function with its names as arguments renames the arguments. -/
theorem Function.Abstracted.renameLocals_apply {other : Renaming} (missing : other.to .one = .one) :
    ∀ {arity : Nat} {build result : Abstracted arity}, Renamed other arity build result →
      ∀ names, (build.apply names).renameLocals other = result.apply (names.map other.to)
  | 0, _, _, renamed, _ => renamed
  | _ + 1, _, _, renamed, [] => by
    have rest := renameLocals_apply missing (renamed .one) []
    rw [missing] at rest
    exact rest
  | _ + 1, _, _, renamed, name :: names => renameLocals_apply missing (renamed name) names

/-- **A Clight function with its names as arguments**: every name of a variable, a temporary or a label,
and every name of a function or constant that it uses. So renaming the function renames the
arguments. The names in its types and fields are no arguments. -/
structure Function.Template where
  arity : Nat
  build : Function.Abstracted arity
  renamed : ∀ other : Renaming, Function.Abstracted.Renamed other arity build build

/-- The function with the names `names`. -/
def Function.Template.apply (template : Function.Template) (names : List Ident) : Function :=
  template.build.apply names

/-- **A function with the local names `names` is the one with the local names `others` when these
are renamed.** Each list has distinct names of the form of a local variable, and the other names
`fixed` of the function have another form. -/
theorem Function.Template.renameLocals_between (template : Function.Template)
    {names others fixed : List Ident} (nodup : names.Nodup) (distinct : others.Nodup)
    (length : names.length = others.length) (left : names.all Ident.isLocal = true)
    (right : others.all Ident.isLocal = true) (stay : ∀ name ∈ fixed, name.isLocal = false) :
    (template.apply (names ++ fixed)).renameLocals (.between names others) =
      template.apply (others ++ fixed) := by
  have onlyLocals := Renaming.onlyLocals_between left right
  rw [Function.Template.apply, Abstracted.renameLocals_apply (onlyLocals _ rfl) (template.renamed _),
    List.map_append, Renaming.map_between nodup distinct length,
    List.map_congr_left fun name member => onlyLocals name (stay name member), List.map_id']
  rfl

end CertiLean.CompCert.V318.Clight
