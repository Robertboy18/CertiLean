/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.String.Byte

/-!
# The contracts of `lean_string_memcmp` and its siblings

`String.Slice.Pattern.Internal.memcmpStr`, `memcmpStrLt` and `memcmpStrCompare` compare the `len`
bytes of two strings from the byte positions `lstart` and `rstart`. Their externs
`lean_string_memcmp`, `lean_string_memcmp_lt` and `lean_string_memcmp_compare` are compiled C++ of
the runtime (Lean 4.37 `src/runtime/object.cpp:2609-2634`, declared at lean.h:1571-1573): they
unbox the three positions, call `memcmp` on the data bytes of the two strings at the unboxed
starts for the unboxed length, and return whether the result is 0, whether it is negative, and
0, 1 or 2 for a negative, zero and positive result (the constructor indices of `Ordering`). This
module states the three as one family of contracts, in the style of `Contract.Entry`:

* `StringMemcmp code`: on two string objects (`Source.Claim.stringObjectRep`) of `text` and `text'`
  and the scalar objects of `i`, `j` and `n` below `2 ^ 63` with `i + n` and `j + n` at most the
  UTF-8 sizes of the two strings, the call returns the C `uint8_t` `code` of the `Ordering` of the
  `n` bytes of `text` from `i` and of `text'` from `j` (`compare` of the `ByteArray` slices:
  `memcmp` compares unsigned bytes lexicographically) and leaves the memory unchanged.
* `stringMemcmpEntry symbol code`: the entry
  `uint8_t symbol(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *)`
  with that rule (the rule reads no MPZ object, so it ignores the ghost); `stringMemcmpEqEntry`,
  `stringMemcmpLtEntry` and `stringMemcmpCompareEntry` are the members of the three C functions,
  at the codes `eqCode`, `ltCode` and `orderingCode`.
* `StringMemcmp.memory_eq`: the rule has no memory effect.
* `stringMemcmpModel code`, `stringMemcmp_model`: an implementation that meets every rule of the
  family, which reads the strings of the two objects (`stringTextModel`) and compares their slices
  at the unboxed words; the attribute `contract_row` records the three entries as the rows of
  `memcmpStr`, `memcmpStrLt` and `memcmpStrCompare`.

The arguments where the slices do not fit in the strings, or where a position or the length is no
scalar object, are outside the contracts: the C code reads past the data there, and the two proof
arguments of the Lean functions (which the C call drops) say that the slices fit, so no compiled
call reaches them.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringObjectRep)

/--
The calls of a C function `uint8_t f(b_lean_obj_arg s1, b_lean_obj_arg s2, b_lean_obj_arg lstart,
b_lean_obj_arg rstart, b_lean_obj_arg len)` that compares two string slices, with the code
`code` of the `Ordering`, that the contract admits: string objects of `text` and `text'`
(`stringObjectRep`) and the scalar objects `lean_box(i)`, `lean_box(j)` and `lean_box(n)` of values
below `2 ^ 63` with `i + n ≤ text.utf8ByteSize` and `j + n ≤ text'.utf8ByteSize`. The result is the
C `uint8_t` `code` of `compare` of the `n` bytes of `text` from `i` and of `text'` from `j`, and the
memory is unchanged.
-/
def StringMemcmp (code : Ordering → UInt32) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ (x y : Value) (text text' : String) (i j n : Nat),
    arguments = [x, y, .long (taggedWord i), .long (taggedWord j), .long (taggedWord n)] ∧
    stringObjectRep.holds memory text x ∧ stringObjectRep.holds memory text' y ∧
    i < Source.Model.bound ∧ j < Source.Model.bound ∧ n < Source.Model.bound ∧
    i + n ≤ text.utf8ByteSize ∧ j + n ≤ text'.utf8ByteSize ∧
    result = .int (code (compare (text.toByteArray.extract i (i + n))
      (text'.toByteArray.extract j (j + n)))) ∧
    finalMemory = memory

/-- The registry entry of
`uint8_t symbol(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *)`, with
the rule `StringMemcmp code` at every ghost. -/
def stringMemcmpEntry (symbol : String) (code : Ordering → UInt32) : Entry where
  spec :=
    ⟨symbol,
      [RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
        RuntimeHeaderClight.objectPointerType LP64ClightContext.context],
      ScalarClight.uint8Type⟩
  rule _ := StringMemcmp code

/-- The C `uint8_t` code of whether an `Ordering` is `.eq`: 1 at `.eq`, 0 elsewhere (the result of
`lean_string_memcmp`). -/
def eqCode : Ordering → UInt32
  | .eq => 1
  | _ => 0

/-- The C `uint8_t` code of whether an `Ordering` is `.lt`: 1 at `.lt`, 0 elsewhere (the result of
`lean_string_memcmp_lt` and `lean_string_dec_lt`). -/
def ltCode : Ordering → UInt32
  | .lt => 1
  | _ => 0

/-- The C `uint8_t` code of an `Ordering`: its constructor index (the result of
`lean_string_memcmp_compare` and `lean_string_compare`). -/
def orderingCode : Ordering → UInt32
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- The registry entry of `lean_string_memcmp`, the C function of `memcmpStr`. -/
def stringMemcmpEqEntry : Entry := stringMemcmpEntry "lean_string_memcmp" eqCode

/-- The registry entry of `lean_string_memcmp_lt`, the C function of `memcmpStrLt`. -/
def stringMemcmpLtEntry : Entry := stringMemcmpEntry "lean_string_memcmp_lt" ltCode

/-- The registry entry of `lean_string_memcmp_compare`, the C function of `memcmpStrCompare`. -/
def stringMemcmpCompareEntry : Entry :=
  stringMemcmpEntry "lean_string_memcmp_compare" orderingCode

/-- The rule has no memory effect. -/
theorem StringMemcmp.memory_eq {code : Ordering → UInt32} {arguments : List Value}
    {memory finalMemory : Memory.State} {result : Value}
    (call : StringMemcmp code arguments memory result finalMemory) : finalMemory = memory := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, same⟩ := call
  exact same

/--
A model implementation of a comparison of string slices with the code `code`. On two pointers and
three words it reads the strings of the two objects (`stringTextModel`), unboxes the words
(`lean_unbox`, the word divided by 2) to `i`, `j` and `n`, and, when the slices fit in the
strings, returns `code` of `compare` of the `n` bytes of the first string from `i` and of the
second from `j`.
-/
def stringMemcmpModel (code : Ordering → UInt32) (memory : Memory.State) :
    List Value → Option Value
  | [.pointer block _, .pointer block' _, .long left, .long right, .long length] =>
      (stringTextModel memory block).bind fun text =>
        (stringTextModel memory block').bind fun text' =>
          let i := left.toNat / 2
          let j := right.toNat / 2
          let n := length.toNat / 2
          if i + n ≤ text.utf8ByteSize ∧ j + n ≤ text'.utf8ByteSize then
            some (.int (code (compare (text.toByteArray.extract i (i + n))
              (text'.toByteArray.extract j (j + n)))))
          else none
  | _ => none

/-- **NON-VACUITY of `StringMemcmp`.** On every two string objects and every three scalar words
whose slices fit in the strings, the model implementation `stringMemcmpModel code` returns a
result, and the rule admits that result with the memory unchanged. -/
theorem stringMemcmp_model (code : Ordering → UInt32) {memory : Memory.State} {x y : Value}
    {text text' : String} {i j n : Nat} (holds : stringObjectRep.holds memory text x)
    (holds' : stringObjectRep.holds memory text' y) (smallLeft : i < Source.Model.bound)
    (smallRight : j < Source.Model.bound) (smallLength : n < Source.Model.bound)
    (fits : i + n ≤ text.utf8ByteSize) (fits' : j + n ≤ text'.utf8ByteSize) :
    ∃ result, stringMemcmpModel code memory
        [x, y, .long (taggedWord i), .long (taggedWord j), .long (taggedWord n)] = some result ∧
      StringMemcmp code [x, y, .long (taggedWord i), .long (taggedWord j), .long (taggedWord n)]
        memory result memory := by
  refine ⟨_, ?_, x, y, text, text', i, j, n, rfl, holds, holds', smallLeft, smallRight,
    smallLength, fits, fits', rfl, rfl⟩
  obtain ⟨block, rfl, -⟩ := id holds
  obtain ⟨block', rfl, -⟩ := id holds'
  have unbox : ∀ {k}, k < Source.Model.bound → (taggedWord k).toNat / 2 = k := fun small => by
    rw [MpzGhost.taggedWord_toNat small]
    omega
  simp only [stringMemcmpModel, stringTextModel_of_holds holds, stringTextModel_of_holds holds',
    Option.bind_some, unbox smallLeft, unbox smallRight, unbox smallLength, fits, fits', and_self,
    ↓reduceIte]

/-! The contract rows of `lean_string_memcmp`, `lean_string_memcmp_lt` and
`lean_string_memcmp_compare`: the entries `stringMemcmpEqEntry`, `stringMemcmpLtEntry` and
`stringMemcmpCompareEntry`, met by `stringMemcmpModel` (`stringMemcmp_model`), for `memcmpStr`,
`memcmpStrLt` and `memcmpStrCompare`. -/
attribute [contract_row "lean_string_memcmp" stringMemcmp_model
  String.Slice.Pattern.Internal.memcmpStr] stringMemcmpEqEntry

attribute [contract_row "lean_string_memcmp_lt" stringMemcmp_model
  String.Slice.Pattern.Internal.memcmpStrLt] stringMemcmpLtEntry

attribute [contract_row "lean_string_memcmp_compare" stringMemcmp_model
  String.Slice.Pattern.Internal.memcmpStrCompare] stringMemcmpCompareEntry

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
