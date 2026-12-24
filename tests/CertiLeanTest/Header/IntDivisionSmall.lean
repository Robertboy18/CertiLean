/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Rows.Int.Division
import CertiLean.Tactic.Axioms
import CertiLeanTest.Header.Int64SintSmall

/-!
# The four `Int` division functions on small `Int`s in a checked program

Scope: `Tactic.Header.IntArith.computes_intDivision_small` (`lean_int_div`, `lean_int_mod`,
`lean_int_ediv`, `lean_int_emod`), `apply_small_of_remainder`, `div?_ofNat_tdiv` and
`rem?_ofNat_tmod`.

* `testProgram`: a checked program with the adapted external `lean_is_scalar`, the Clight1
  `lean_scalar_to_int` and `lean_scalar_to_int64` (`NatCompareClight.clight1ScalarToIntFunction` at
  `int` and at `int64_t`) over the inline header's `lean_unbox`, the Clight1 `lean_int64_to_int`
  over the Clight1 `lean_box` of LP64 and the four Clight1 functions
  `IntArithClight.Division.function op`, at the identifiers `ids`, `boxIds` and `headerIds` of
  `CertiLeanTest.Header.Int64SintSmall` (`1` to `30`), `divisionIds` and `bigId` (`31` to `40`
  and `44` to `51`), `unboxId`, `scalarArgumentId` and `scalarTemporaryId` (`41` to `43`) and
  `divisionId op` (`52` to `55`).
* `division_computes`: for each `op`, at `IsScalarRuntimeLayer.extend base` for every base runtime
  `base`, `Division.function op` of `testProgram` has an execution returning the scalar object of
  `op.contract.apply a b` on the scalar objects of every small `a` and every small `b` whenever
  `op.contract.apply a b` is small (`Computes`: for every initial memory there exists a final memory
  preserving its existing blocks such that, for every continuation, some finite execution returns
  the stated value to `continuation.callContinuation` in that final memory): the premises of
  `computes_intDivision_small` on the program and the runtime hold there (its satisfiability
  instance; `names_nodup`, the five targets and `zeroBoxTarget` by `decide` and list membership,
  `boxPointer` by `rfl`, `isScalar` by `IsScalarRuntimeLayer.includes_extend`).
* `remainder_computes`: the remainders without the premise on the result
  (`apply_small_of_remainder`).
* `division_computes_negative`, `division_computes_negativeDivisor` and `division_computes_zero`:
  the instances of the four functions at `a = -7` and `b = 2` (`-3`, `-1`, `-4`, `1`), at `a = -7`
  and `b = -2` (`3`, `-1`, `4`, `1`) and at `a = 5` and `b = 0` (the branch `v2 == 0`: `0`, `5`,
  `0`, `5`), whose `Int`s are `IntSmall` (by `decide`), so `firstSmall`, `secondSmall` and
  `resultSmall` are satisfiable.
* `quotient_not_small`: at `a = -2 ^ 31` and `b = -1` the quotients are not small, so
  `resultSmall` is not always true.
* `div?_tdiv_negative` and `rem?_tmod_negative`: the instances of `div?_ofNat_tdiv` and
  `rem?_ofNat_tmod` at `a = -7` and `b = 2`, whose three premises hold by `decide`.

This is a satisfiability instance at one program, not a generated program: no dispatcher node
calls the four functions, and the contract route reaches the quotients that
`ToClight.intArithDefinitions` lowers through `IntArithBig.DivisionTargets.callReturn`, not
through these theorems.
-/

namespace CertiLeanTest.Header.IntDivisionSmall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.IntArith
open CertiLean.EmitC.IntArithClight (DivisionIdentifiers Division clight1Int64ToIntFunction)
open CertiLean.Source.Model (IntSmall intPayload)
open CertiLeanTest.Header.Int64SintSmall (headerIds ids boxIds)

/-- The `lean_object *` of the inline header. -/
abbrev testPointer : Clight.CType := InlineHeaderClight.objectPointerType headerIds

/-- The identifiers of the four functions beyond `ids`: `31`, `32` and `34` to `40` and `44` to
`51`. -/
abbrev divisionIds : DivisionIdentifiers where
  scalarToInt := .bit1 (.bit1 (.bit1 (.bit1 .one)))
  intToInt := .bit0 (.bit0 (.bit0 (.bit0 (.bit0 .one))))
  longFirst := .bit0 (.bit1 (.bit0 (.bit0 (.bit0 .one))))
  longSecond := .bit1 (.bit1 (.bit0 (.bit0 (.bit0 .one))))
  longQuotient := .bit0 (.bit0 (.bit1 (.bit1 (.bit0 .one))))
  longRemainder := .bit1 (.bit0 (.bit1 (.bit1 (.bit0 .one))))
  intFirst := .bit0 (.bit0 (.bit1 (.bit0 (.bit0 .one))))
  intSecond := .bit1 (.bit0 (.bit1 (.bit0 (.bit0 .one))))
  intQuotient := .bit0 (.bit1 (.bit1 (.bit1 (.bit0 .one))))
  intRemainder := .bit1 (.bit1 (.bit1 (.bit1 (.bit0 .one))))
  longBox := .bit0 (.bit0 (.bit0 (.bit0 (.bit1 .one))))
  longCorrection := .bit1 (.bit0 (.bit0 (.bit0 (.bit1 .one))))
  firstInt := .bit0 (.bit1 (.bit1 (.bit0 (.bit0 .one))))
  secondInt := .bit1 (.bit1 (.bit1 (.bit0 (.bit0 .one))))
  intBox := .bit0 (.bit1 (.bit0 (.bit0 (.bit1 .one))))
  intCorrection := .bit1 (.bit1 (.bit0 (.bit0 (.bit1 .one))))
  intResult := .bit0 (.bit0 (.bit0 (.bit1 (.bit0 .one))))

/-- The slow paths `lean_int_big_div` and the others, `33`; the program does not define it, as the
four functions do not call it on small `Int`s. -/
abbrev bigId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit0 (.bit0 .one))))

/-- The internal `lean_unbox` that `lean_scalar_to_int` and `lean_scalar_to_int64` call, `41`. -/
abbrev unboxId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit1 (.bit0 .one))))

/-- The parameter of `lean_scalar_to_int` and `lean_scalar_to_int64`, `42`. -/
abbrev scalarArgumentId : Clight.Ident := .bit0 (.bit1 (.bit0 (.bit1 (.bit0 .one))))

/-- The temporary of `lean_scalar_to_int` and `lean_scalar_to_int64`, `43`. -/
abbrev scalarTemporaryId : Clight.Ident := .bit1 (.bit1 (.bit0 (.bit1 (.bit0 .one))))

/-- The identifiers of `lean_int_div`, `lean_int_mod`, `lean_int_ediv` and `lean_int_emod`, `52`
to `55`. -/
def divisionId : Division → Clight.Ident
  | .tdiv => .bit0 (.bit0 (.bit1 (.bit0 (.bit1 .one))))
  | .tmod => .bit1 (.bit0 (.bit1 (.bit0 (.bit1 .one))))
  | .ediv => .bit0 (.bit1 (.bit1 (.bit0 (.bit1 .one))))
  | .emod => .bit1 (.bit1 (.bit1 (.bit0 (.bit1 .one))))

/-- The Clight1 reader of `op`: `lean_scalar_to_int` for the quotients, `lean_scalar_to_int64` for
the remainders. -/
abbrev readerFunction (op : Division) : Clight.Function :=
  NatCompareClight.clight1ScalarToIntFunction testPointer unboxId scalarArgumentId scalarTemporaryId
    op.readType

/-- The Clight1 function `op` of the test program. -/
abbrev divisionFunction (op : Division) : Clight.Function :=
  Division.function op testPointer ids divisionIds bigId

/-- The definitions of the callees of the four functions: the adapted `lean_is_scalar`,
`lean_scalar_to_int`, `lean_scalar_to_int64`, `lean_unbox`, `lean_int64_to_int` and `lean_box`. -/
def calleeDefinitions : List (Clight.Ident × Clight.GlobDef) :=
  [(ids.isScalar, .function (.external AdaptedHeader.isScalar [testPointer]
      AdaptedHeader.uint8Type Clight.defaultCallingConvention)),
    (Division.tdiv.reader ids divisionIds, .function (.internal (readerFunction .tdiv))),
    (Division.tmod.reader ids divisionIds, .function (.internal (readerFunction .tmod))),
    (unboxId, .function (.internal (Clight1Header.unboxFunction headerIds))),
    (ids.int64ToInt, .function (.internal (clight1Int64ToIntFunction testPointer ids))),
    (ids.box, .function (.internal
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds)))]

/-- The program input of the callees and of the four functions, generated from `Division.all`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := calleeDefinitions ++
    Division.all.map fun op => (divisionId op, .function (.internal (divisionFunction op)))
  publicNames := []
  main := divisionId .tdiv

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The names of `testInput` are distinct. -/
theorem names_nodup : (testProgram.input.definitions.map Prod.fst).Nodup := by decide

/-- A callee definition is a definition of `testInput`. -/
theorem mem_callee {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ calleeDefinitions) :
    entry ∈ testProgram.input.definitions :=
  List.mem_append_left _ member

/-- **The satisfiability instance of `computes_intDivision_small`.** For each `op`, at
`IsScalarRuntimeLayer.extend base` for every base runtime `base`, `Division.function op` of
`testProgram` has an execution returning the scalar object of `op.contract.apply a b` on the scalar
objects of every small `a` and every small `b`, `b = 0` included, whenever `op.contract.apply a b`
is small (`Computes`: for every initial memory there exists a final memory preserving its existing
blocks such that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory; it says nothing about the other executions).
-/
theorem division_computes (base : Interface) (op : Division) {a b : Int} (firstSmall : IntSmall a)
    (secondSmall : IntSmall b) (resultSmall : IntSmall (op.contract.apply a b)) :
    Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction op)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (op.contract.apply a b)))) :=
  computes_intDivision_small op (program := testProgram)
    (runtime := IsScalarRuntimeLayer.extend base) (headerIds := headerIds) (ids := ids)
    (d := divisionIds) (big := bigId) (scalarUnbox := unboxId) (scalarArgument := scalarArgumentId)
    (scalarTemporary := scalarTemporaryId) boxIds (by cases op <;> decide)
    ⟨names_nodup, mem_callee (.head _), by cases op <;> decide⟩
    ⟨names_nodup, mem_callee (by cases op <;> first | exact .tail _ (.head _) |
        exact .tail _ (.tail _ (.head _))), by cases op <;> decide⟩
    (.internal rfl ⟨names_nodup, mem_callee (.tail _ (.tail _ (.tail _ (.head _)))),
      by cases op <;> decide⟩)
    ⟨names_nodup, mem_callee (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      by cases op <;> decide⟩
    ⟨names_nodup, mem_callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      by decide⟩
    (fun _ => ⟨names_nodup,
      mem_callee (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
      by cases op <;> decide⟩)
    rfl (IsScalarRuntimeLayer.includes_extend base) firstSmall secondSmall resultSmall

/-- `division_computes` at the remainders, whose results on small `Int`s are small
(`apply_small_of_remainder`). -/
theorem remainder_computes (base : Interface) {op : Division} (remainder : op.quotient = false)
    {a b : Int} (firstSmall : IntSmall a) (secondSmall : IntSmall b) :
    Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction op)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload (op.contract.apply a b)))) :=
  division_computes base op firstSmall secondSmall
    (apply_small_of_remainder remainder firstSmall secondSmall)

/-- `division_computes` at a small `a`, a small `b` and a small value `r` of `op.contract.apply a
b`, all checked by `decide`. -/
theorem computes_of_apply (base : Interface) (op : Division) (a b r : Int)
    (firstSmall : IntSmall a) (secondSmall : IntSmall b) (resultSmall : IntSmall r)
    (value : op.contract.apply a b = r) :
    Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction op)
      [.long (taggedWord (intPayload a)), .long (taggedWord (intPayload b))]
      (.long (taggedWord (intPayload r))) := by
  subst value
  exact division_computes base op firstSmall secondSmall resultSmall

/-- The instances of `division_computes` at `a = -7` and `b = 2`: `lean_int_div`, `lean_int_mod`,
`lean_int_ediv` and `lean_int_emod` have executions returning the scalar objects of `-3`, `-1`,
`-4` and `1` (the corrections of `ediv` and `emod` taken, with `0 < d`). Each statement is
`Computes`: for every initial memory there exists a final memory preserving its existing blocks such
that, for every continuation, some finite execution returns the stated value to
`continuation.callContinuation` in that final memory. -/
theorem division_computes_negative (base : Interface) :
    Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .tdiv)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload 2))]
        (.long (taggedWord (intPayload (-3)))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .tmod)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload 2))]
        (.long (taggedWord (intPayload (-1)))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .ediv)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload 2))]
        (.long (taggedWord (intPayload (-4)))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .emod)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload 2))]
        (.long (taggedWord (intPayload 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact computes_of_apply base _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- The instances of `division_computes` at `a = -7` and `b = -2`: the four functions have
executions returning the scalar objects of `3`, `-1`, `4` and `1` (the corrections of `ediv` and
`emod` taken, with `d < 0`). Each statement is `Computes`, as in `division_computes_negative`. -/
theorem division_computes_negativeDivisor (base : Interface) :
    Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .tdiv)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload (-2)))]
        (.long (taggedWord (intPayload 3))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .tmod)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload (-2)))]
        (.long (taggedWord (intPayload (-1)))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .ediv)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload (-2)))]
        (.long (taggedWord (intPayload 4))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .emod)
        [.long (taggedWord (intPayload (-7))), .long (taggedWord (intPayload (-2)))]
        (.long (taggedWord (intPayload 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact computes_of_apply base _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- The instances of `division_computes` at `a = 5` and `b = 0` (the branch `v2 == 0`): the
quotients have executions returning `lean_box(0)`, the scalar object of `0`, and the remainders
`a1`, the scalar object of `5`. Each statement is `Computes`, as in
`division_computes_negative`. -/
theorem division_computes_zero (base : Interface) :
    Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .tdiv)
        [.long (taggedWord (intPayload 5)), .long (taggedWord (intPayload 0))]
        (.long (taggedWord (intPayload 0))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .tmod)
        [.long (taggedWord (intPayload 5)), .long (taggedWord (intPayload 0))]
        (.long (taggedWord (intPayload 5))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .ediv)
        [.long (taggedWord (intPayload 5)), .long (taggedWord (intPayload 0))]
        (.long (taggedWord (intPayload 0))) ∧
      Computes testProgram (IsScalarRuntimeLayer.extend base) (divisionFunction .emod)
        [.long (taggedWord (intPayload 5)), .long (taggedWord (intPayload 0))]
        (.long (taggedWord (intPayload 5))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact computes_of_apply base _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- At `a = -2 ^ 31` and `b = -1` both arguments are small and both quotients are `2 ^ 31`, which
is not small: the premise `resultSmall` of `division_computes` fails there. -/
theorem quotient_not_small :
    IntSmall (-2 ^ 31) ∧ IntSmall (-1) ∧ ¬ IntSmall (Division.tdiv.contract.apply (-2 ^ 31) (-1)) ∧
      ¬ IntSmall (Division.ediv.contract.apply (-2 ^ 31) (-1)) := by
  decide

/-- The instance of `div?_ofNat_tdiv` at `a = -7` and `b = 2`: the C quotient of the words of `-7`
and `2` is the word of `Int.tdiv (-7) 2`. -/
theorem div?_tdiv_negative :
    FixedWord.div? .signed (UInt64.ofNat ((-7 : Int) % 2 ^ 64).toNat)
        (UInt64.ofNat ((2 : Int) % 2 ^ 64).toNat) =
      some (UInt64.ofNat ((Int.tdiv (-7) 2) % 2 ^ 64).toNat) :=
  div?_ofNat_tdiv (by decide) (by decide) (by decide)

/-- The instance of `rem?_ofNat_tmod` at `a = -7` and `b = 2`: the C remainder of the words of
`-7` and `2` is the word of `Int.tmod (-7) 2`. -/
theorem rem?_tmod_negative :
    FixedWord.rem? .signed (UInt64.ofNat ((-7 : Int) % 2 ^ 64).toNat)
        (UInt64.ofNat ((2 : Int) % 2 ^ 64).toNat) =
      some (UInt64.ofNat ((Int.tmod (-7) 2) % 2 ^ 64).toNat) :=
  rem?_ofNat_tmod (by decide) (by decide) (by decide)

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms names_nodup division_computes remainder_computes computes_of_apply
  division_computes_negative division_computes_negativeDivisor division_computes_zero
  div?_tdiv_negative rem?_tmod_negative

end CertiLeanTest.Header.IntDivisionSmall
