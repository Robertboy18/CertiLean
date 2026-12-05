/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.IntMod
import LeanCodegen.Tactic.Axioms
import LeanCodegenTest.Header.Int64SintSmall

/-!
# `lean_int_mod` on small `Int`s in a checked program

Scope: `Tactic.Header.IntArith.computes_intTmod_small` and `rem?_ofNat_tmod` (`lean_int_mod`).

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the Clight1
  `lean_scalar_to_int64` (`NatCompareClight.clight1ScalarToIntFunction` at `int64_t`) over the
  inline header's `lean_unbox`, the Clight1 `lean_int64_to_int` over the Clight1 `lean_box` of LP64
  and the Clight1 `lean_int_mod` (`IntArithClight.clight1IntModFunction`), at the identifiers
  `ids`, `boxIds` and `headerIds` of `LeanCodegenTest.Header.Int64SintSmall` (`1` to `30`),
  `modIds` (`31` to `40`) and `unboxId`, `scalarArgumentId`, `scalarTemporaryId` and `modId`
  (`41` to `44`).
* `intTmod_computes`: at `IsScalarRuntimeLayer.extend base` for every base runtime `base`,
  `lean_int_mod` of `testProgram` has an execution returning the scalar object of `Int.tmod a b` on
  the scalar objects of every small `a` and every small `b` (`Computes`: for every initial memory
  there exists a final memory preserving its existing blocks such that, for every continuation, some
  finite execution returns the stated value to `continuation.callContinuation` in that final
  memory): the eight premises of `computes_intTmod_small` on the program and the runtime hold there
  (its satisfiability instance; `names_nodup` and the five targets by `decide`, `boxPointer` by
  `rfl`, `isScalar` by `IsScalarRuntimeLayer.includes_extend`), and `firstSmall` and `secondSmall`
  stay hypotheses.
* `intTmod_computes_negative` and `intTmod_computes_zero`: the instances at `a = -7`, `b = 3`
  (`Int.tmod (-7) 3 = -1`, where `-7 % 3 = 2`) and at `a = 5`, `b = 0` (the branch `v2 == 0`),
  whose `Int`s are `IntSmall` (by `decide`), so `firstSmall` and `secondSmall` are satisfiable too.
* `rem?_tmod_negative`: the instance of `rem?_ofNat_tmod` at `a = -7` and `b = 3`, whose three
  premises hold by `decide`.

This is a satisfiability instance at one program, not a generated program: no dispatcher node
calls the row and `ToClight.intArithDefinitions` does not lower `lean_int_mod`, so no
`certified_decide` goal reaches it.
-/

namespace LeanCodegenTest.Header.IntModSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.IntArith
open LeanCodegen.EmitC.IntArithClight (ModIdentifiers clight1Int64ToIntFunction
  clight1IntModFunction)
open LeanCodegen.Source.Model (IntSmall intPayload)
open LeanCodegenTest.Header.Int64SintSmall (headerIds ids boxIds)

/-- The `lean_object *` of the inline header. -/
abbrev testPointer : Clight.CType := InlineHeaderClight.objectPointerType headerIds

/-- The identifiers of `lean_int_mod` beyond `ids`, `31` to `40`. -/
abbrev modIds : ModIdentifiers where
  scalarToInt := .bit1 (.bit1 (.bit1 (.bit1 .one)))
  intToInt := .bit0 (.bit0 (.bit0 (.bit0 (.bit0 .one))))
  bigMod := .bit1 (.bit0 (.bit0 (.bit0 (.bit0 .one))))
  longFirst := .bit0 (.bit1 (.bit0 (.bit0 (.bit0 .one))))
  longSecond := .bit1 (.bit1 (.bit0 (.bit0 (.bit0 .one))))
  intFirst := .bit0 (.bit0 (.bit1 (.bit0 (.bit0 .one))))
  intSecond := .bit1 (.bit0 (.bit1 (.bit0 (.bit0 .one))))
  firstInt := .bit0 (.bit1 (.bit1 (.bit0 (.bit0 .one))))
  secondInt := .bit1 (.bit1 (.bit1 (.bit0 (.bit0 .one))))
  intResult := .bit0 (.bit0 (.bit0 (.bit1 (.bit0 .one))))

/-- The internal `lean_unbox` that `lean_scalar_to_int64` calls, `41`. -/
abbrev unboxId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit1 (.bit0 .one))))

/-- The parameter of `lean_scalar_to_int64`, `42`. -/
abbrev scalarArgumentId : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit1 (.bit0 .one))))

/-- The temporary of `lean_scalar_to_int64`, `43`. -/
abbrev scalarTemporaryId : Clight.Ident := .bit1 (.bit1 (.bit0 (.bit1 (.bit0 .one))))

/-- The identifier of `lean_int_mod`, `44`. -/
abbrev modId : Clight.Ident := .bit0 (.bit0 (.bit1 (.bit1 (.bit0 .one))))

/-- The Clight1 `lean_scalar_to_int64` of the test program. -/
abbrev scalarToInt64Function : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction testPointer unboxId scalarArgumentId scalarTemporaryId
    ScalarClight.signedLongType

/-- The program input of the adapted `lean_is_scalar`, `lean_scalar_to_int64`, `lean_unbox`,
`lean_int64_to_int`, `lean_box` and `lean_int_mod`. -/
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
      (modId, .function (.internal (clight1IntModFunction testPointer ids modIds)))]
  publicNames := []
  main := modId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_intTmod_small`.** At
`IsScalarRuntimeLayer.extend base` for every base runtime `base`, `lean_int_mod` of `testProgram`
has an execution returning the scalar object of `Int.tmod a b` on the scalar objects of every small
`a` and every small `b`, `b = 0` included (`Computes`: for every initial memory there exists a final
memory preserving its existing blocks such that, for every continuation, some finite execution
returns the stated value to `continuation.callContinuation` in that final memory; it says nothing
about the other executions). -/
theorem intTmod_computes (base : Interface) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1IntModFunction testPointer ids modIds)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (a.tmod b)))) :=
  computes_intTmod_small (program := testProgram) (runtime := IsScalarRuntimeLayer.extend base)
    (headerIds := headerIds) (ids := ids) (m := modIds) (scalarUnbox := unboxId)
    (scalarArgument := scalarArgumentId) (scalarTemporary := scalarTemporaryId) boxIds (by decide)
    ⟨by decide, .head _, by decide⟩ ⟨by decide, .tail _ (.head _), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.head _)), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩
    ⟨by decide, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide⟩ rfl
    (IsScalarRuntimeLayer.includes_extend base) firstSmall secondSmall

/-- The instance of `intTmod_computes` at `a = -7` and `b = 3`, whose `Int`s are `IntSmall`:
`lean_int_mod` has an execution returning the scalar object of `-1` (the truncated remainder;
`-7 % 3` is `2`). The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem intTmod_computes_negative (base : Interface) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1IntModFunction testPointer ids modIds)
      [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload 3))]
      (.long (taggedWord (intPayload (-1)))) := by
  have computes := intTmod_computes base (a := -7) (b := 3) (by decide) (by decide)
  rwa [show Int.tmod (-7) 3 = -1 by decide] at computes

/-- The instance of `intTmod_computes` at `a = 5` and `b = 0` (the branch `v2 == 0`): `lean_int_mod`
has an execution returning the scalar object of `5`. The statement is `Computes`: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. -/
theorem intTmod_computes_zero (base : Interface) :
    Computes testProgram (IsScalarRuntimeLayer.extend base)
      (clight1IntModFunction testPointer ids modIds)
      [.long (taggedWord (intPayload 5)), .long (taggedWord (intPayload 0))]
      (.long (taggedWord (intPayload 5))) := by
  have computes := intTmod_computes base (a := 5) (b := 0) (by decide) (by decide)
  rwa [show Int.tmod 5 0 = 5 by decide] at computes

/-- The instance of `rem?_ofNat_tmod` at `a = -7` and `b = 3`: the C remainder of the words of
`-7` and `3` is the word of `Int.tmod (-7) 3`. -/
theorem rem?_tmod_negative :
    Word64.rem? .signed (UInt64.ofNat ((-7 : Int) % 2 ^ 64).toNat)
        (UInt64.ofNat ((3 : Int) % 2 ^ 64).toNat) =
      some (UInt64.ofNat ((Int.tmod (-7) 3) % 2 ^ 64).toNat) :=
  rem?_ofNat_tmod (by decide) (by decide) (by decide)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms intTmod_computes intTmod_computes_negative intTmod_computes_zero rem?_tmod_negative

end LeanCodegenTest.Header.IntModSmall
