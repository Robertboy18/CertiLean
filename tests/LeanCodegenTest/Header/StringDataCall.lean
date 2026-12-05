/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Header.ExternalCallTotal
import LeanCodegen.Runtime.Header.Inline.CallSiteString

/-!
# NON-VACUITY of the call of `lean_string_data` as an owned-call step

* `toListFunction_callsReturnOwned`: the body `t = lean_string_data(s); return t;` returns the
  list of `"hi"` built from the memory after the release (`StringDataRuntimeLayer.stringDataValue`)
  at `StringDataRuntimeLayer.extend base` (`CallsReturnOwned`, at every base interface, frame and
  owned set that contains the string's block) from the state whose memory `shared` holds the
  string object `"hi"` with count 2 at the pointer in `s`: `CallsReturnOwned.stringData` on
  `[s]`, whose release stores the count 1, and the state after the call holds a fresh list
  `['h', 'i']` (`MemRep.Fresh`) at the pointer in `t`.
* `sharedString`, `toListFunction_callsReturnOwned_some`: from every memory, the model allocation
  of the literal `"hi"` (count 1) with the store of 2 at its count word (the store of `lean_inc`)
  is such a memory, and the store of 1 succeeds there, so the premises of
  `CallsReturnOwned.stringData` hold of a state.
-/

namespace LeanCodegenTest.Header.StringDataCall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.Source.Claim

/-- The temporaries of `toList`: the string `s` and the list `t`. -/
abbrev sourceTemp : Clight.Ident := .one
@[inherit_doc sourceTemp] abbrev listTemp : Clight.Ident := .bit0 .one
/-- The global definitions: `lean_string_data` and `toList`. -/
abbrev stringDataId : Clight.Ident := .bit1 .one
@[inherit_doc stringDataId] abbrev toListId : Clight.Ident := .bit0 (.bit0 .one)

/-- `lean_object *toList() { t = lean_string_data(s); return t; }`, with the string `s` a
temporary. -/
def toListFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(sourceTemp, ExternalCallTotal.objectType),
    (listTemp, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some listTemp)
      (.variable stringDataId (.function [ExternalCallTotal.objectType]
        ExternalCallTotal.objectType Clight.defaultCallingConvention))
      [.tempVariable sourceTemp ExternalCallTotal.objectType])
    (.return (some (.tempVariable listTemp ExternalCallTotal.objectType)))

/-- The program of `toList` and the header declaration of `lean_string_data`. -/
def toListInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(stringDataId, .function (.external
        (StringDataRuntimeLayer.stringDataExternal LP64ClightContext.context)
        [ExternalCallTotal.objectType] ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (toListId, .function (.internal toListFunction))]
  publicNames := []
  main := toListId

/-- The checked program of `toListInput`. -/
def toListProgram : CheckedProgram where
  input := toListInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `CallsReturnOwned.stringData`.** When `shared` holds the
string object `"hi"` with count 2 at `.pointer block 0`, `block` is owned, `s` holds that pointer
and the store of the count 1 gives `released`, the body of `toList` returns the list of `"hi"`
built from `released` at `StringDataRuntimeLayer.extend base`, at every frame `locals`: the call of
`lean_string_data` on `[s]` is the step `CallsReturnOwned.stringData`, whose next state holds a
fresh list `['h', 'i']` at the pointer in `t` (`StringDataRuntimeLayer.stringDataChars_of_lt`: the
length 2 is below `2 ^ 32`), and `return t` returns it. -/
theorem toListFunction_callsReturnOwned (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals : LocalEnvironment (clightModel toListProgram (StringDataRuntimeLayer.extend base)))
    (owned : Block → Prop) {shared released : Memory.State} {block : Block}
    (inside : owned block)
    (string : stringRep.holds shared "hi" (.pointer block Offset.zero))
    (count : DecRef.CountAt shared block Offset.zero 2)
    (stored : shared.store .int32 block 0 (.int (1 : Int32).toUInt32) = some released)
    (var : Clight.Ident → Clight.CType →
      Option (clightModel toListProgram (StringDataRuntimeLayer.extend base)).Value)
    (temps : TempEnvironment (clightModel toListProgram (StringDataRuntimeLayer.extend base))) :
    CallsReturnOwned toListProgram (StringDataRuntimeLayer.extend base) toListFunction locals
      owned toListFunction.body []
      (fun memory var' temps' => memory = shared ∧ var' = var ∧
        temps' = temps.set sourceTemp (.pointer block Offset.zero))
      (StringDataRuntimeLayer.stringDataValue "hi" released) := by
  exact .sequence (CallsReturnOwned.stringData projectionIds
    (S' := fun memory var' temps' => var' = var ∧
      temps' = (temps.set sourceTemp (.pointer block Offset.zero)).set listTemp
        (StringDataRuntimeLayer.stringDataValue "hi" released) ∧
      (MemRep.image projectionIds (Encoding.list Encoding.char)).Fresh released memory
        ['h', 'i'] (StringDataRuntimeLayer.stringDataValue "hi" released))
    ⟨by decide, .head _, by decide⟩
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      refine ⟨block, "hi", 2, 1, rfl, inside, string, count, by decide,
        Memory.State.validAccess_of_store stored, fun released' release _ fresh => ?_⟩
      have same : released' = released := by
        cases release with
        | decrement count' _ store =>
          cases DecRef.CountAt.unique count count'
          exact Option.some.inj (store.symm.trans stored)
        | cold count' notAbove _ _ =>
          cases DecRef.CountAt.unique count count'
          exact absurd (by decide) notAbove
        | persistent count' =>
          exact absurd (DecRef.CountAt.unique count count') (by decide)
      subst same
      have chars : StringDataRuntimeLayer.stringDataChars "hi" = ['h', 'i'] :=
        (StringDataRuntimeLayer.stringDataChars_of_lt (by decide)).trans (by decide)
      rw [chars] at fresh
      exact ⟨rfl, rfl, fresh (by decide)⟩)
    (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl, -⟩ := hS; rfl)))

/-- **A shared string object.** From every memory, the model allocation of the literal `"hi"`
(`stringAllocationMemory`, count 1) with 2 stored at its count word holds the string object `"hi"`
with count 2 at the next block of the literal memory, and the store of the count 1 succeeds
there. -/
theorem sharedString (memory : Memory.State) :
    ∃ (literal shared released : Memory.State),
      stringRep.holds shared "hi" (.pointer literal.nextBlock Offset.zero) ∧
      DecRef.CountAt shared literal.nextBlock Offset.zero 2 ∧
      shared.store .int32 literal.nextBlock 0 (.int (1 : Int32).toUInt32) = some released := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory "hi"
  obtain ⟨_, _, -, allocated, fresh⟩ := stringAllocationMemory_fresh argumentMemory (by decide)
  have writable := stringAllocationMemory_countWritable allocated
  obtain ⟨shared, store⟩ := Memory.State.store_exists_of_validAccess _ .int32 _ 0
    (.int (2 : Int32).toUInt32) writable
  obtain ⟨released, store'⟩ := Memory.State.store_exists_of_validAccess _ .int32 _ 0
    (.int (1 : Int32).toUInt32) (by rw [Memory.State.validAccess_store store]; exact writable)
  exact ⟨literal, shared, released, stringRep_holds_store_count store fresh.1,
    DecRef.CountAt.of_store store, store'⟩

/-- **The premises of `CallsReturnOwned.stringData` hold of a state.** From every memory, the
memory `shared` of `sharedString` holds `"hi"` with count 2 at `.pointer literal.nextBlock 0`,
and at every owned set that contains that block the body of `toList` returns the list of `"hi"`
from the state of that memory with `s` holding the pointer. -/
theorem toListFunction_callsReturnOwned_some (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals : LocalEnvironment (clightModel toListProgram (StringDataRuntimeLayer.extend base)))
    (memory : Memory.State)
    (var : Clight.Ident → Clight.CType →
      Option (clightModel toListProgram (StringDataRuntimeLayer.extend base)).Value)
    (temps : TempEnvironment (clightModel toListProgram (StringDataRuntimeLayer.extend base))) :
    ∃ (literal shared released : Memory.State),
      stringRep.holds shared "hi" (.pointer literal.nextBlock Offset.zero) ∧
      ∀ owned : Block → Prop, owned literal.nextBlock →
        CallsReturnOwned toListProgram (StringDataRuntimeLayer.extend base) toListFunction locals
          owned toListFunction.body []
          (fun memory' var' temps' => memory' = shared ∧ var' = var ∧
            temps' = temps.set sourceTemp (.pointer literal.nextBlock Offset.zero))
          (StringDataRuntimeLayer.stringDataValue "hi" released) :=
  let ⟨literal, shared, released, string, count, stored⟩ := sharedString memory
  ⟨literal, shared, released, string, fun owned inside =>
    toListFunction_callsReturnOwned base projectionIds locals owned inside string count stored var
      temps⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms toListFunction_callsReturnOwned sharedString toListFunction_callsReturnOwned_some
  CallsReturnOwned.stringData

end LeanCodegenTest.Header.StringDataCall
