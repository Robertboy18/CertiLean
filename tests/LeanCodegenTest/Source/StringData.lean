/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Source.Claim.StringData
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.Tactic.Axioms

/-!
# NON-VACUITY of the `lean_string_data` model layer (`StringDataRuntimeLayer`)

* `persistentString`: for every string `text` that fits and every memory, the model allocation of
  `lean_mk_string_unchecked` of a literal `text`, with 0 stored at its count word (the store that
  `lean_mark_persistent` makes), is a string object `text` of count 0
  (`stringAllocationMemory_countWritable`, `stringRep_holds_store_count`);
* `persistentString_marked`: every run of the walk of `lean_mark_persistent` from that memory keeps
  the string object (`stringRep_holds_markPersistentMemoryRun`);
* `persistentString_call`: over `Runtime.Interface.empty` (a base without a `lean_string_data`
  call, so the premise `StringDataRuntimeLayer.Layer` holds), `lean_string_data` on that string
  has a model call (`StringDataRuntimeLayer.Call.data` with the `persistent` release), for every
  string that fits;
* `hi_fresh`: for `"hi"` from `Memory.empty`, the result of that call is a fresh list `['h', 'i']`
  (`StringDataRuntimeLayer.fresh_of_externalCall_persistent_of_lt`: `"hi"` is nonempty and below
  `2 ^ 32` characters) and does not hold `['h']`; `hi_holds`: it holds `['h', 'i']`
  (`StringDataRuntimeLayer.holds_of_externalCall_of_lt`);
* `persistentString_result_marked`: for every string that fits, every run of the walk of
  `lean_mark_persistent` from the final memory of the call keeps the result holding
  `stringDataChars text` (`StringDataRuntimeLayer.holds_of_externalCall_markPersistentMemoryRun`);
* the 32-bit count, at every string of a given length (symbolic, no string is built):
  `stringDataChars_of_length_eq` (`2 ^ 32` characters: the list is empty) and
  `stringDataChars_of_length_eq_succ` (`2 ^ 32 + 1` characters: the first character), and at the
  string `wide` of `2 ^ 32` characters `'a'` (`wide_length`): `wide_stringDataChars` (its list is
  empty although `wide.toList` is not, so the premise `text.length < 2 ^ 32` of
  `StringDataRuntimeLayer.stringDataChars_of_lt` fails there and its conclusion too) and
  `wide_succ_stringDataChars` (at `2 ^ 32 + 1` characters the list is `['a']`);
  `hi_stringDataChars`: below the bound (`"hi"`) the list is `['h', 'i']`.
-/

namespace LeanCodegenTest.Source.StringData

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Source.Claim

/-- **A persistent string object.** For every string `text` that fits and every memory, a literal
memory and the memory after `stringAllocationMemory` on it and the store of 0 at the count word of
the string hold a string object `text` of count 0 at the next block of the literal memory. -/
theorem persistentString (memory : Memory.State) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ literal marked : Memory.State,
      stringRep.holds marked text (.pointer literal.nextBlock Offset.zero) ∧
      DecRef.CountAt marked literal.nextBlock Offset.zero 0 := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨_, _, -, allocated, fresh⟩ := stringAllocationMemory_fresh argumentMemory fits
  obtain ⟨marked, store⟩ := Memory.State.store_exists_of_validAccess _ .int32 _ 0
    (.int (0 : Int32).toUInt32) (stringAllocationMemory_countWritable allocated)
  exact ⟨literal, marked, stringRep_holds_store_count store fresh.1, DecRef.CountAt.of_store store⟩

/-- **The walk of `lean_mark_persistent` keeps the string.** For every string `text` that fits and
every memory, every run of the walk of `lean_mark_persistent` from the memory of
`persistentString`, from every worklist, keeps the string object `text`. -/
theorem persistentString_marked (memory : Memory.State) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ literal marked : Memory.State,
      stringRep.holds marked text (.pointer literal.nextBlock Offset.zero) ∧
      ∀ (input : Clight.ProgramInput) (worklist worklist' : List Value) (later : Memory.State),
        MarkPersistentMemoryRun input worklist marked worklist' later →
          stringRep.holds later text (.pointer literal.nextBlock Offset.zero) := by
  obtain ⟨literal, marked, string, -⟩ := persistentString memory text fits
  exact ⟨literal, marked, string, fun _ _ _ _ run =>
    stringRep_holds_markPersistentMemoryRun run string⟩

/-- The interface without external calls has no `lean_string_data` call. -/
theorem layer_empty : StringDataRuntimeLayer.Layer Runtime.Interface.empty :=
  ⟨fun _ call => call⟩

/-- **A model call of `lean_string_data`.** For every string `text` that fits and every memory,
`lean_string_data` on the persistent string of `persistentString` has a call in
`StringDataRuntimeLayer.extend Runtime.Interface.empty` that returns the list of `text` in the
memory of the list. -/
theorem persistentString_call (memory : Memory.State) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ literal marked : Memory.State,
      stringRep.holds marked text (.pointer literal.nextBlock Offset.zero) ∧
      DecRef.CountAt marked literal.nextBlock Offset.zero 0 ∧
      (StringDataRuntimeLayer.extend Runtime.Interface.empty).externalCall
        (StringDataRuntimeLayer.stringDataExternal LP64ClightContext.context)
        [.pointer literal.nextBlock Offset.zero] marked ()
        (StringDataRuntimeLayer.stringDataValue text marked)
        (StringDataRuntimeLayer.stringDataMemory text marked) := by
  obtain ⟨literal, marked, string, count⟩ := persistentString memory text fits
  exact ⟨literal, marked, string, count, Or.inr (.data string (.persistent count))⟩

/-- **The result for `"hi"` is a fresh `['h', 'i']`.** From `Memory.empty`, the result of the call
of `persistentString_call` on `"hi"` is a fresh list `['h', 'i']` from the memory of the call, and
it does not hold `['h']`. -/
theorem hi_fresh (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ marked result finalMemory,
      (MemRep.image projectionIds (Encoding.list Encoding.char)).Fresh marked finalMemory
        ['h', 'i'] result ∧
      ¬ (MemRep.image projectionIds (Encoding.list Encoding.char)).holds finalMemory ['h']
        result := by
  obtain ⟨_, marked, string, count, call⟩ := persistentString_call Memory.empty "hi" (by decide)
  obtain ⟨fresh, -⟩ := StringDataRuntimeLayer.fresh_of_externalCall_persistent_of_lt layer_empty
    projectionIds string count (by decide) (by decide) call
  exact ⟨marked, _, _, fresh, fun h =>
    nomatch (MemRep.image projectionIds (Encoding.list Encoding.char)).functional _ _ _ _
      fresh.1 h⟩

/-- **The result for `"hi"` holds `['h', 'i']`.** From `Memory.empty`, the result of the call of
`persistentString_call` on `"hi"` holds `['h', 'i']` in the final memory
(`StringDataRuntimeLayer.holds_of_externalCall_of_lt`: `"hi"` is below `2 ^ 32` characters). -/
theorem hi_holds (projectionIds : ProjectionHeaderClight.Identifiers) :
    ∃ result finalMemory,
      (MemRep.image projectionIds (Encoding.list Encoding.char)).holds finalMemory ['h', 'i']
        result := by
  obtain ⟨_, _, string, -, call⟩ := persistentString_call Memory.empty "hi" (by decide)
  exact ⟨_, _, StringDataRuntimeLayer.holds_of_externalCall_of_lt layer_empty projectionIds string
    (by decide) call⟩

/-- **The walk of `lean_mark_persistent` keeps the result.** For every string `text` that fits and
every memory, every run of the walk of `lean_mark_persistent` from the final memory of the call of
`persistentString_call`, from every worklist, keeps the result holding `stringDataChars text`. -/
theorem persistentString_result_marked (projectionIds : ProjectionHeaderClight.Identifiers)
    (memory : Memory.State) (text : String)
    (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (literal marked : Memory.State) (result : Value) (finalMemory : Memory.State),
      (StringDataRuntimeLayer.extend Runtime.Interface.empty).externalCall
        (StringDataRuntimeLayer.stringDataExternal LP64ClightContext.context)
        [.pointer literal.nextBlock Offset.zero] marked () result finalMemory ∧
      ∀ (input : Clight.ProgramInput) (worklist worklist' : List Value) (later : Memory.State),
        MarkPersistentMemoryRun input worklist finalMemory worklist' later →
          (MemRep.image projectionIds (Encoding.list Encoding.char)).holds later
            (StringDataRuntimeLayer.stringDataChars text) result := by
  obtain ⟨literal, marked, string, -, call⟩ := persistentString_call memory text fits
  exact ⟨literal, marked, _, _, call, fun _ _ _ _ run =>
    StringDataRuntimeLayer.holds_of_externalCall_markPersistentMemoryRun layer_empty projectionIds
      string call run⟩

/-- **At `2 ^ 32` characters the list of `lean_string_data` is empty**, for every string of that
length: the count `2 ^ 32` has low 32 bits 0. -/
theorem stringDataChars_of_length_eq (text : String) (length : text.length = 2 ^ 32) :
    StringDataRuntimeLayer.stringDataChars text = [] := by
  simp [StringDataRuntimeLayer.stringDataChars, length]

/-- **At `2 ^ 32 + 1` characters the list of `lean_string_data` is the first character**, for
every string of that length: the count has low 32 bits 1. -/
theorem stringDataChars_of_length_eq_succ (text : String) (length : text.length = 2 ^ 32 + 1) :
    StringDataRuntimeLayer.stringDataChars text = text.toList.take 1 := by
  simp [StringDataRuntimeLayer.stringDataChars, length]

/-- The string of `2 ^ 32` characters `'a'` (a term, never evaluated). -/
def wide : String := String.ofList (List.replicate (2 ^ 32) 'a')

/-- `wide` has `2 ^ 32` characters (by the length equations: `simp` or a reduction would build the
list). -/
theorem wide_length : wide.length = 2 ^ 32 :=
  String.length_ofList.trans List.length_replicate

/-- **The narrowing is not vacuous.** The list of `lean_string_data` of `wide` is empty although
`wide.toList` is not: the bound `text.length < 2 ^ 32` of `stringDataChars_of_lt` fails at `wide`,
and so does its conclusion. -/
theorem wide_stringDataChars :
    StringDataRuntimeLayer.stringDataChars wide = [] ∧ wide.toList ≠ [] ∧ ¬ wide.length < 2 ^ 32 :=
  ⟨stringDataChars_of_length_eq wide wide_length,
    fun empty => Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 32)
      (List.length_replicate.symm.trans
        (congrArg List.length (String.toList_ofList.symm.trans empty))),
    fun bound => Nat.lt_irrefl _ (wide_length ▸ bound)⟩

/-- At `2 ^ 32 + 1` characters `'a'` the list of `lean_string_data` is `['a']`. -/
theorem wide_succ_stringDataChars :
    StringDataRuntimeLayer.stringDataChars
      (String.ofList (List.replicate (2 ^ 32 + 1) 'a')) = ['a'] :=
  (stringDataChars_of_length_eq_succ _ (String.length_ofList.trans List.length_replicate)).trans
    ((congrArg (List.take 1) (String.toList_ofList.trans List.replicate_succ)).trans
      (List.take_succ_cons.trans (congrArg (List.cons 'a') List.take_zero)))

/-- Below the bound the list of `lean_string_data` is the string's: `['h', 'i']` for `"hi"`. -/
theorem hi_stringDataChars : StringDataRuntimeLayer.stringDataChars "hi" = ['h', 'i'] :=
  (StringDataRuntimeLayer.stringDataChars_of_lt (by decide)).trans (by decide)

/-- info: #assert_axioms: checked 36, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms persistentString persistentString_marked layer_empty persistentString_call hi_fresh
  hi_holds
  persistentString_result_marked Memory.State.loadBytes_store_of_ge stringRep_holds_store_count
  stringRep_holds_markPersistentMemoryRun stringAllocationMemory_countWritable
  StringDataRuntimeLayer.stringDataName StringDataRuntimeLayer.stringDataExternal
  StringDataRuntimeLayer.stringDataMemory StringDataRuntimeLayer.stringDataValue
  StringDataRuntimeLayer.Call StringDataRuntimeLayer.Call.data StringDataRuntimeLayer.extend
  StringDataRuntimeLayer.Layer StringDataRuntimeLayer.eq_of_externalCall
  StringDataRuntimeLayer.eq_of_externalCall_persistent StringDataRuntimeLayer.holds_of_externalCall
  StringDataRuntimeLayer.holds_of_externalCall_markPersistentMemoryRun
  StringDataRuntimeLayer.fresh_of_externalCall_persistent stringDataChars_of_length_eq
  stringDataChars_of_length_eq_succ wide wide_length wide_stringDataChars wide_succ_stringDataChars
  hi_stringDataChars StringDataRuntimeLayer.stringDataChars
  StringDataRuntimeLayer.stringDataChars_of_lt StringDataRuntimeLayer.toNat_lt_smallNatBound
  StringDataRuntimeLayer.holds_of_externalCall_of_lt
  StringDataRuntimeLayer.fresh_of_externalCall_persistent_of_lt

end LeanCodegenTest.Source.StringData
