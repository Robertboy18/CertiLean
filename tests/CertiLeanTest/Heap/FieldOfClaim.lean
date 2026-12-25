/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Heap.FieldOf
import CertiLean.Simulation.Concrete.Heap.Module.Claim
import CertiLean.Source.ClaimExternal

/-!
# `fieldOf` on a placed pair as a claim at Lean's spec

* `fieldOf_closedCall`: the closed call of `fieldOf` on the placed pair `(m, n)` returns
  `.scalar (.uint32 m)`, the value of `EndToEnd.FieldOf.fieldOf (m, n)`.
* `pairInputs`: the pairs placed by `pairArguments`, as `CountedSignature.PlacedInputs` of the
  signature of `fieldOf`.
* `fieldOf_returnsCorrectly`: the generated C function of `fieldOf` returns
  `scalarValue (.uint32 (EndToEnd.FieldOf.fieldOf p))` from every placed pair `p`
  (`CountedModule.returnsCorrectly_of_imageArguments`), the existential form;
* `fieldOfClosed`: the C functions of `fieldOf`, `field`, `lean_ctor_get`, `lean_unbox_uint32` and
  the header functions they call are closed under calls into themselves, with no external call
  (`externalCallsClosed_of_names`);
* `fieldOf_totalCorrect`: total correctness of `fieldOf` at its Lean definition in every runtime
  interface, by `totalCorrect_of_externalCallsClosed_values`; partial correctness is
  `(fieldOf_totalCorrect runtime).partialCorrect`.
-/

namespace CertiLeanTest.Heap.FieldOf

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd.FieldOf
open CertiLean.Source.Claim
open CertiLean.EndToEnd (scalarValue)

noncomputable section

/-- **The closed call of `fieldOf` on a placed pair.** For every pair `(m, n)` of `UInt32`, the
closed call (`Source.closedCall` over `Runtime.model basePrimitives`) of `fieldOf` on the reference
to the pair placed by `pairArguments m n` returns `.scalar (.uint32 (fieldOf (m, n)))`: the call of
`field` projects the first field `lean_box(m)` and unboxes it. -/
theorem fieldOf_closedCall (m n : UInt32) :
    ∃ finalState,
      CertiLean.Source.closedCall (rt := CertiLean.Runtime.model basePrimitives)
        fieldDeclarations basePrimitives.call CertiLean.Source.Model.enter
        CertiLean.Source.Model.leave `CertiLean.EndToEnd.FieldOf.fieldOf
        (pairArguments m n).sources (pairArguments m n).image.source finalState
        (.scalar (.uint32 (CertiLean.EndToEnd.FieldOf.fieldOf (m, n)))) := by
  have unboxed : (m.toNat.toUInt32 : UInt32) = CertiLean.EndToEnd.FieldOf.fieldOf (m, n) :=
    UInt32.ofNat_toNat
  rw [← unboxed]
  exact ⟨_, CertiLean.Source.closedCall_body (d := fieldOfDeclaration) (.tail _ (.head _))
    fieldOfValue_eq rfl
    (.letStep (.fullApply (.cons (.fvar rfl) .nil)
      (CertiLean.Source.closedCall_body (d := fieldDeclaration) (.head _) fieldValue_eq rfl
        (.letStep (.objectProjection rfl (.constructor rfl rfl rfl))
          (.letStep (.unbox rfl .uint32) (.return rfl)))))
      (.return rfl))⟩

/-- The pairs `(m, n)` placed by `pairArguments m n`, as placed inputs of the signature of
`fieldOf`: the reference has the parameter type, the floors are 0, and the pointer is cast to the
parameter type in every memory. -/
def pairInputs (runtime : Concrete.Runtime.Interface) :
    (fieldOfSignature runtime).PlacedInputs (UInt32 × UInt32) where
  arguments pair := pairArguments pair.1 pair.2
  typed _ := pairArguments_typed
  meets _ := ParametersAtLeast.zero _ _ _
  casted pair initialMemory := pairArguments_casted runtime pair.1 pair.2 initialMemory

/-- **`fieldOf` at Lean's spec, `ReturnsCorrectly` (neither partial correctness nor total correctness).** For every
runtime interface and every headroom with `1 + headroom < 2 ^ 31`, every call of the generated C
function of `fieldOf` on a pair `p` placed by `pairArguments` in any memory, at a call
continuation (`pairInputs`), has a run that returns the `int` value of
`EndToEnd.FieldOf.fieldOf p` (`CountedModule.returnsCorrectly_of_imageArguments` with
`fieldOf_closedCall`). -/
theorem fieldOf_returnsCorrectly (runtime : Concrete.Runtime.Interface) {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31) :
    ReturnsCorrectly (clightRun checked runtime fieldOfLowered.function)
      (pairInputs runtime).inputs
      (clightOutputs checked runtime (fun b => scalarValue (.uint32 b)) uint32Value_injective)
      CertiLean.EndToEnd.FieldOf.fieldOf :=
  (fieldOf_countedModule runtime).returnsCorrectly_of_imageArguments
    (signatures_fieldOf runtime) (pairInputs runtime) room .uint32 uint32Value_injective
    CertiLean.EndToEnd.FieldOf.fieldOf fun pair => fieldOf_closedCall pair.1 pair.2

/-- The source names of the internal C functions that a call of `fieldOf` runs: its own, the one of
`field`, `lean_ctor_get` and `lean_unbox_uint32` with the header functions they call. -/
noncomputable def fieldOfNames : List String :=
  [fieldOfFunction.definition.name, fieldFunction.definition.name, "lean_ctor_get",
    "lean_ctor_obj_cptr", "lean_to_ctor", "lean_unbox_uint32", "lean_unbox", "lean_ctor_get_uint32"]

/-- Each name of `fieldOfNames` defines an internal function whose body calls only the functions
of `fieldOfNames` and whose parameters and locals avoid their names, by `kernel_rfl` (a helper for
`fieldOfClosed`, no compilation claim). -/
theorem fieldOfNames_check : namesClosedCheck checked [] fieldOfNames = true := by
  kernel_rfl

/-- The functions named by `fieldOfNames` are closed under calls into themselves in
`clightModel checked runtime` with the Clight1 entry, with no external call, by
`externalCallsClosed_of_names` with `fieldOfNames_check`: the `ExternalCallsClosed` premise of
total correctness. -/
theorem fieldOfClosed (runtime : Concrete.Runtime.Interface) :
    ClightSemantics.ExternalCallsClosed (clightModel checked runtime)
      (Clight1FunctionEntry checked runtime) (NamedFunctions checked fieldOfNames) (fun _ => False)
      (namedCallee checked ([] ++ fieldOfNames)) :=
  externalCallsClosed_of_names programCertificate.definitionNamesNodup fieldOfNames_check
    fun _ member => (List.not_mem_nil member).elim

/-- **Total correctness of `fieldOf` at Lean's spec.** For every runtime interface, every execution of the
generated C function of `fieldOf`, from a call on a pair `p` placed by `pairArguments` in any
memory at a call continuation (`pairInputs`), ends, and every outcome at which it ends is the
`int` value of `EndToEnd.FieldOf.fieldOf p`, by `totalCorrect_of_externalCallsClosed_values` with
`fieldOfClosed` and `fieldOf_returnsCorrectly` at headroom 0. Partial correctness is its `partialCorrect`. -/
theorem fieldOf_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem checked runtime fieldOfLowered.function)
      ((pairInputs runtime).inputs.atCalls fun _ _ represented => ⟨represented.1, trivial⟩)
      (clightOutputs checked runtime (fun b => scalarValue (.uint32 b)) uint32Value_injective)
      CertiLean.EndToEnd.FieldOf.fieldOf :=
  totalCorrect_of_externalCallsClosed_values (I := (pairInputs runtime).inputs)
    (fieldOfClosed runtime) (fun outside => outside.elim)
    ⟨fieldOfFunction.definition.name, List.mem_cons_self .., by kernel_rfl⟩
    (fun _ _ represented => ⟨represented.1, trivial⟩) (fun _ _ _ represented => represented)
    (fieldOf_returnsCorrectly runtime (headroom := 0) (by decide))

end

end CertiLeanTest.Heap.FieldOf
