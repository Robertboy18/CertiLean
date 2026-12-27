/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.ArrayCall
public import CertiLean.Simulation.Concrete.Body.ArrayCheck

/-!
# `SizeReady` from lookups that the kernel evaluates

`SizeReady program ids boxIds`, the program premises of the `Array.size` step of the table
(`callee_callRunAt` at `.size`), holds by closed equations that the kernel decides per program:

* `freshIn function identifier`: a Boolean function, evaluated by the kernel and linear in the
  parameters and local variables of `function`, that no parameter or local variable of `function`
  has the number (`Positive.toNat`) of `identifier`.
* `CallTarget.ofFunctionAt`: in a program with distinct definition names, the internal function
  that `functionAt` finds at `identifier` is the call target (`CallTarget`) of `identifier` in every
  function for which `freshIn` holds. For every program and every function.
* `SizeReady.ofFunctionAt`: `SizeReady program ids boxIds` from the three functions that
  `functionAt` finds at `ids.size`, `ids.toString` and `ids.box`, one `freshIn` conjunction and the
  offset of `m_size`. For every program and all identifiers.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (Identifiers sizeFunction toStringFunction)
open CertiLean.EmitC.ArraySizeClight

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- No parameter or local variable of `function` has the number of `identifier`
(`Positive.toNat`). Evaluated by the kernel; linear in the parameters and variables. -/
def freshIn (function : Clight.Function) (identifier : Clight.Ident) : Bool :=
  (function.parameters ++ function.variables).all fun entry => entry.1.toNat != identifier.toNat

/-- In a program with distinct definition names, the internal function `callee` that `functionAt`
finds at `identifier` is the call target of `identifier` in every function `function` for which
`freshIn function identifier` holds. -/
theorem CallTarget.ofFunctionAt {program : CheckedProgram} {function callee : Clight.Function}
    {identifier : Clight.Ident} (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (found : functionAt program.input.definitions identifier = some (.internal callee))
    (fresh : freshIn function identifier = true) :
    CallTarget program function identifier callee where
  namesNodup := nodup
  member := mem_of_functionAt found
  absent member := by
    obtain ⟨entry, inEntries, same⟩ := List.mem_map.mp member
    have differs := List.all_eq_true.mp fresh entry inEntries
    rw [same] at differs
    exact absurd differs (by simp)

/-- **`SizeReady` by lookups.** In a program with distinct definition names, `SizeReady program ids
boxIds` holds when `functionAt` finds `lean_array_size` at `ids.size`, `lean_to_array` at
`ids.toString` and the Clight1 `lean_box` of `boxIds` at `ids.box`, `ids.size` and `ids.box` are
fresh in `lean_array_get_size` and `ids.toString` in `lean_array_size` (`freshIn`), and the
composite environment places `m_size` at byte 8. Every premise is a closed equation that the
kernel decides for a given program and identifiers. -/
theorem SizeReady.ofFunctionAt {program : CheckedProgram} {ids : Identifiers}
    {boxIds : InitializationHeaderClight.Identifiers}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (size : functionAt program.input.definitions ids.size =
      some (.internal (sizeFunction objectPointer ids)))
    (toArray : functionAt program.input.definitions ids.toString =
      some (.internal (toStringFunction objectPointer ids)))
    (box : functionAt program.input.definitions ids.box =
      some (.internal (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds)))
    (fresh : (freshIn (getSizeFunction objectPointer ids) ids.size &&
      freshIn (getSizeFunction objectPointer ids) ids.box &&
      freshIn (sizeFunction objectPointer ids) ids.toString) = true)
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full)) :
    SizeReady program ids boxIds := by
  simp only [Bool.and_eq_true] at fresh
  exact ⟨CallTarget.ofFunctionAt nodup size fresh.1.1, CallTarget.ofFunctionAt nodup toArray fresh.2,
    CallTarget.ofFunctionAt nodup box fresh.1.2, sizeOffset⟩

end CertiLean.Tactic.Certify.ArrayCall
