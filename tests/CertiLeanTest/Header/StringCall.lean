/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Certify.StringCall
import CertiLean.EndToEnd.Certify.ArrayCallLet

/-!
# The external call step of `String.utf8ByteSize` at an extended runtime

The premise `strings` of `Tactic.Certify.StringCall.measureExternal_callRunAt` holds at the
tie `StringTie` itself, and its premise `includes` holds at every
runtime that extends a base runtime by the calls of the contract of `lean_string_utf8_byte_size`
(`ContractLayer.includesOf_union`), so the theorem applies there to every source step of
`String.utf8ByteSize` (`byteSize_measureStep`). The step holds on the string object of `"ab"`
allocated in the empty state, with the tagged 2, and the tie `StringTie` holds at the empty state
in every world and memory.
-/

namespace CertiLeanTest.Header.StringCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Tactic.Certify.StringCall

/-- `measureExternal_callRunAt` at the runtime that extends `base` by the calls of
`Contract.stringUtf8ByteSizeEntry`, for every source step of `String.utf8ByteSize`. -/
example {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    (base : Runtime.Interface) (ghost : MpzGhost)
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step :
      CertiLean.Source.Model.ArrayOp.Step .utf8ByteSize arguments state finalState result) :
    ExternalCallRunAt StringTie program
      (externalUnion base (ContractLayer.Call [Contract.stringUtf8ByteSizeEntry] ghost base))
      projectionIds Contract.stringUtf8ByteSizeEntry.external [] (fun _ => True) arguments state
      finalState result :=
  measureExternal_callRunAt id (ContractLayer.includesOf_union _ base ghost)
    (byteSize_measureStep step) trivial

/-- The step of `String.utf8ByteSize` on the string object of `"ab"` (`m_size = 3`: the two
bytes and the terminator) at address 0 of the state that allocates it: the tagged 2, the state
kept. -/
example : CertiLean.Source.Model.ArrayOp.Step .utf8ByteSize [.heap 0]
    (CertiLean.Runtime.State.empty.allocate (CertiLean.Runtime.HeapObject.initialString "ab")).1
    (CertiLean.Runtime.State.empty.allocate (CertiLean.Runtime.HeapObject.initialString "ab")).1
    (.tagged 2) :=
  ⟨0, _, 3, 3, 2, CertiLean.Runtime.stringRuntimeBytes "ab", rfl,
    CertiLean.Runtime.State.allocate_lookup _ _, rfl, by decide, rfl, rfl⟩

/-- The tie holds at the empty state, which has no object, in every world and every memory. -/
example (allocation : BlockAllocation) (memory : Memory.State) :
    StringTie allocation CertiLean.Runtime.State.empty memory := by
  intro address object size capacity length bytes found
  cases found

/-- The premise `notString` of `StringTie.allocate` and `StringTie.replaceObject` holds at the
array object of `lean_mk_empty_array_with_capacity`, of every capacity and list of elements. -/
example (capacity : Nat) (elements : List CertiLean.Runtime.Value) :
    ∀ size capacity' length bytes,
      (CertiLean.Source.Model.arrayObject capacity elements).payload ≠
        .string size capacity' length bytes := by
  intro size capacity' length bytes same
  cases same

/-- The tie of the array route, the array tie beside the string and thunk ties under a true
premise, keeps
the laws of `TieKeeps` at every identifiers, and it holds at the empty state in every world and
every memory. -/
example (projectionIds : ProjectionHeaderClight.Identifiers) (allocation : BlockAllocation)
    (memory : Memory.State) :
    TieKeeps projectionIds (CertiLean.Tactic.Certify.ArrayCall.RouteTie True) ∧
      CertiLean.Tactic.Certify.ArrayCall.RouteTie True allocation
        CertiLean.Runtime.State.empty memory :=
  ⟨CertiLean.Tactic.Certify.ArrayCall.RouteTie.keeps True projectionIds, by
    unfold CertiLean.Tactic.Certify.ArrayCall.RouteTie
    refine ⟨?_, ?_⟩
    · intro address object size capacity elements found
      cases found
    · intro _
      refine ⟨fun address object size capacity length bytes found => ?_,
        fun address object value closure found => ?_⟩ <;> cases found⟩

end CertiLeanTest.Header.StringCall
