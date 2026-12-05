/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.IntEmod
import LeanCodegen.Tactic.Axioms
import LeanCodegenTest.Header.Int64SintSmall

/-!
# `lean_int_emod` on small `Int`s in a checked program

Scope: `Tactic.Header.IntArith.computes_intEmod_small`.

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the Clight1
  `lean_scalar_to_int64` (`NatCompareClight.clight1ScalarToIntFunction` at `int64_t`) over the
  inline header's `lean_unbox`, the Clight1 `lean_int64_to_int` over the Clight1 `lean_box` of LP64
  and the Clight1 `lean_int_emod` (`IntArithClight.clight1IntEmodFunction`), at the identifiers
  `ids`, `boxIds` and `headerIds` of `LeanCodegenTest.Header.Int64SintSmall` (`1` to `30`),
  `emodIds` (`31` to `44`) and `unboxId`, `scalarArgumentId`, `scalarTemporaryId` and `emodId`
  (`45` to `48`).
* `intEmod_computes`: at `IsScalarRuntimeLayer.extend base` for every base runtime `base`,
  `lean_int_emod` of `testProgram` has an execution returning the scalar object of `a % b` on the
  scalar objects of every small `a` and every small `b` (`Computes`: for every initial memory there
  exists a final memory preserving its existing blocks such that, for every continuation, some
  finite execution returns the stated value to `continuation.callContinuation` in that final
  memory): the ten premises of `computes_intEmod_small` hold at that program and runtime (its
  satisfiability instance; `names_nodup` and the five targets by `decide`, `boxPointer` by `rfl`,
  `isScalar` by `IsScalarRuntimeLayer.includes_extend`).
* `intEmod_computes_negative` and `intEmod_computes_zero`: the instances at `a = -7`, `b = 3`
  (`-7 % 3 = 2`) and at `a = 5`, `b = 0` (the branch `d == 0`), whose `Int`s are `IntSmall` (by
  `decide`), so the premises `firstSmall` and `secondSmall` are satisfiable too.

This is a satisfiability instance at one program, not a generated program: no dispatcher node
calls the row and `ToClight.intArithDefinitions` does not lower `lean_int_emod`, so no
`certified_decide` goal reaches it.
-/

namespace LeanCodegenTest.Header.IntEmodSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.IntArith
open LeanCodegen.EmitC.IntArithClight (EmodIdentifiers clight1Int64ToIntFunction
  clight1IntEmodFunction)
open LeanCodegen.Source.Model (IntSmall intPayload)
open LeanCodegenTest.Header.Int64SintSmall (headerIds ids boxIds)

/-- The `lean_object *` of the inline header. -/
abbrev testPointer : Clight.CType := InlineHeaderClight.objectPointerType headerIds

/-- The identifiers of `lean_int_emod` beyond `ids`, `31` to `44`. -/
abbrev emodIds : EmodIdentifiers where
  scalarToInt := .bit1 (.bit1 (.bit1 (.bit1 .one)))
  intToInt := .bit0 (.bit0 (.bit0 (.bit0 (.bit0 .one))))
  bigEmod := .bit1 (.bit0 (.bit0 (.bit0 (.bit0 .one))))
  longN := .bit0 (.bit1 (.bit0 (.bit0 (.bit0 .one))))
  longD := .bit1 (.bit1 (.bit0 (.bit0 (.bit0 .one))))
  longR := .bit0 (.bit0 (.bit1 (.bit0 (.bit0 .one))))
  intN := .bit1 (.bit0 (.bit1 (.bit0 (.bit0 .one))))
  intD := .bit0 (.bit1 (.bit1 (.bit0 (.bit0 .one))))
  intR := .bit1 (.bit1 (.bit1 (.bit0 (.bit0 .one))))
  longCorrection := .bit0 (.bit0 (.bit0 (.bit1 (.bit0 .one))))
  firstInt := .bit1 (.bit0 (.bit0 (.bit1 (.bit0 .one))))
  secondInt := .bit0 (.bit1 (.bit0 (.bit1 (.bit0 .one))))
  intCorrection := .bit1 (.bit1 (.bit0 (.bit1 (.bit0 .one))))
  intResult := .bit0 (.bit0 (.bit1 (.bit1 (.bit0 .one))))

/-- The internal `lean_unbox` that `lean_scalar_to_int64` calls, `45`. -/
abbrev unboxId : Clight.Ident := .bit1 (.bit0 (.bit1 (.bit1 (.bit0 .one))))

/-- The parameter of `lean_scalar_to_int64`, `46`. -/
abbrev scalarArgumentId : Clight.Ident := .bit0 (.bit1 (.bit1 (.bit1 (.bit0 .one))))

/-- The temporary of `lean_scalar_to_int64`, `47`. -/
abbrev scalarTemporaryId : Clight.Ident := .bit1 (.bit1 (.bit1 (.bit1 (.bit0 .one))))

/-- The identifier of `lean_int_emod`, `48`. -/
abbrev emodId : Clight.Ident := .bit0 (.bit0 (.bit0 (.bit0 (.bit1 .one))))

/-- The Clight1 `lean_scalar_to_int64` of the test program. -/
abbrev scalarToInt64Function : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction testPointer unboxId scalarArgumentId scalarTemporaryId
    ScalarClight.signedLongType

/-- The program input of the adapted `lean_is_scalar`, `lean_scalar_to_int64`, `lean_unbox`,
`lean_int64_to_int`, `lean_box` and `lean_int_emod`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.isScalar, .function (.external AdaptedHeader.isScalar [testPointer]
        AdaptedHeader.uint8Type Clight.defaultCallingConvention)),
      (ids.scalarToInt64, .function (.internal scalarToInt64Function)),
      (unboxId, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (ids.int64ToInt, .function (.internal (clight1Int64ToIntFunction testPointer ids))),
      (ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (emodId, .function (.internal (clight1IntEmodFunction testPointer ids emodIds)))]
  publicNames := []
  main := emodId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_intEmod_small`.** At
`IsScalarRuntimeLayer.extend base` for every base runtime `base`, `lean_int_emod` of `testProgram`
has an execution returning the scalar object of `a % b` on the scalar objects of every small `a` and
every small `b`, `b = 0` included (`Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory; it says nothing about the
other executions). -/
theorem intEmod_computes (base : Interface) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1IntEmodFunction testPointer ids emodIds)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (a % b)))) :=
  computes_intEmod_small (program := testProgram) (runtime := IsScalarRuntimeLayer.extend base)
    (headerIds := headerIds) (ids := ids) (e := emodIds) (scalarUnbox := unboxId)
    (scalarArgument := scalarArgumentId) (scalarTemporary := scalarTemporaryId) boxIds (by decide)
    ⟨by decide, .head _, by decide⟩ ⟨by decide, .tail _ (.head _), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩ rfl
    (IsScalarRuntimeLayer.includes_extend base) firstSmall secondSmall

/-- The instance of `intEmod_computes` at `a = -7` and `b = 3`, whose `Int`s are `IntSmall`:
`lean_int_emod` has an execution returning the scalar object of `2`. The statement is `Computes`:
for every initial memory there exists a final memory preserving its existing blocks such that, for
every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem intEmod_computes_negative (base : Interface) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1IntEmodFunction testPointer ids emodIds)
      [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload 3))]
      (.long (taggedWord (intPayload 2))) := by
  have computes := intEmod_computes base (a := -7) (b := 3) (by decide) (by decide)
  rwa [show (-7 : Int) % 3 = 2 by decide] at computes

/-- The instance of `intEmod_computes` at `a = 5` and `b = 0` (the branch `d == 0`): `lean_int_emod`
has an execution returning the scalar object of `5`. The statement is `Computes`: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. -/
theorem intEmod_computes_zero (base : Interface) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1IntEmodFunction testPointer ids emodIds)
      [.long (taggedWord (intPayload 5)), .long (taggedWord (intPayload 0))]
      (.long (taggedWord (intPayload 5))) := by
  have computes := intEmod_computes base (a := 5) (b := 0) (by decide) (by decide)
  rwa [show (5 : Int) % 0 = 5 by decide] at computes

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms intEmod_computes intEmod_computes_negative intEmod_computes_zero

end LeanCodegenTest.Header.IntEmodSmall
