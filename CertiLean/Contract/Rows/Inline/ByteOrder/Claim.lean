/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.ByteOrder.Pair
public import CertiLean.Contract.Rows.Inline.ByteOrder.Pair

/-!
# Byte-array and string order at Clight

The proofs cover equal or unequal lengths, the empty inputs, all byte
values and aliases. Each code uses the portable `memcmp` lowering of
`ByteOrder.Body`. The result encodings are independent of the magnitude
of any nonzero library answer, by `order_of_sign` and `less_of_sign`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteOrder

/-- Three-way comparison of arbitrary byte arrays. -/
@[inline_row _root_.ByteArray.compare]
theorem array_refines :
    Refines (.of (.calls ByteArray.compare) _ bytes_within) (Scalars .byte)
      (whole .bytes .order "lean_byte_array_compare") :=
  Reply.order.arrays _

/-- The decision procedure for strict byte-array order. -/
@[inline_row _root_.ByteArray.decidableLT]
theorem strict_refines :
    Refines (.of (.calls ByteArray.decidableLT) _ strict_within) (Scalars .byte)
      (whole .bytes .less "lean_byte_array_dec_lt") :=
  Reply.less.arrays _

/-- Lexicographic order of the live UTF-8 bytes, including embedded NULs. -/
@[inline_row _root_.String.compare]
theorem text_refines :
    Refines (.of (.calls String.compare) _ text_within) Objects
      (whole .text .order "lean_string_compare") :=
  Reply.order.strings _

end CertiLean.Tactic.Header.Inline.ByteOrder
