/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Header.Int64Sint
import LeanCodegen.Tactic.Axioms

/-!
# `lean_int64_to_int_sint` on an `Int64` with a small `Int` in a checked program

Scope: `Tactic.Header.IntArith.computes_int64ToIntSint_small`.

* `testProgram`: a checked program with the Clight1 `lean_box` of LP64, the Clight1
  `lean_int64_to_int` and the Clight1 `lean_int64_to_int_sint` at the identifiers `ids` and the
  local `arg`.
* `int64ToIntSint_computes`: at every runtime, `lean_int64_to_int_sint` of `testProgram` has an
  execution returning `taggedWord (intPayload x.toInt)` on the word `x.toUInt64` of every
  `x : Int64` whose `Int` is `IntSmall`: the premises of `computes_int64ToIntSint_small` hold at
  that program (its satisfiability instance).
* `int64ToIntSint_computes_negative`: the instance at `x = -1000`, whose `Int` is `IntSmall` (by
  `decide`), so the premise `small` is satisfiable too.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegenTest.Header.Int64SintSmall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.IntArith
open LeanCodegen.EmitC.IntArithClight (clight1Int64ToIntFunction clight1Int64ToIntSintFunction)
open LeanCodegen.Source.Model (IntSmall intPayload)

/-- The inline header identifiers of the generated programs. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The identifiers `1` to `21` of the `Int` slice of the header. -/
abbrev ids : IntArithClight.Identifiers where
  isScalar := .one
  scalarToInt64 := .bit0 .one
  int64ToInt := .bit1 .one
  box := .bit0 (.bit0 .one)
  bigInt64ToInt := .bit1 (.bit0 .one)
  value := .bit0 (.bit1 .one)
  argument := .bit1 (.bit1 .one)
  first := .bit0 (.bit0 (.bit0 .one))
  second := .bit1 (.bit0 (.bit0 .one))
  boxTemporary := .bit0 (.bit1 (.bit0 .one))
  bigTemporary := .bit1 (.bit1 (.bit0 .one))
  minimumTemporary := .bit0 (.bit0 (.bit1 .one))
  bothTemporary := .bit1 (.bit0 (.bit1 .one))
  maximumTemporary := .bit0 (.bit1 (.bit1 .one))
  firstLongTemporary := .bit1 (.bit1 (.bit1 .one))
  secondLongTemporary := .bit0 (.bit0 (.bit0 (.bit0 .one)))
  resultTemporary := .bit1 (.bit0 (.bit0 (.bit0 .one)))
  callTemporary := .bit0 (.bit1 (.bit0 (.bit0 .one)))
  firstScalarTemporary := .bit1 (.bit1 (.bit0 (.bit0 .one)))
  scalarsTemporary := .bit0 (.bit0 (.bit1 (.bit0 .one)))
  secondScalarTemporary := .bit1 (.bit0 (.bit1 (.bit0 .one)))

/-- The local `arg` of `lean_int64_to_int_sint`, `22`. -/
abbrev arg : Clight.Ident := .bit0 (.bit1 (.bit1 (.bit0 .one)))

/-- The identifier of `lean_int64_to_int_sint`, `23`. -/
abbrev sintId : Clight.Ident := .bit1 (.bit1 (.bit1 (.bit0 .one)))

/-- The identifiers of the Clight1 `lean_box` (`lean_box` at `ids.box`, the others `24` to
`30`). -/
abbrev boxIds : InitializationHeaderClight.Identifiers where
  box := ids.box
  boxParameter := .bit0 (.bit0 (.bit0 (.bit1 .one)))
  mkOk := .bit1 (.bit0 (.bit0 (.bit1 .one)))
  mkOkParameter := .bit0 (.bit1 (.bit0 (.bit1 .one)))
  mkOkResult := .bit1 (.bit1 (.bit0 (.bit1 .one)))
  mkOkAllocTemporary := .bit0 (.bit0 (.bit1 (.bit1 .one)))
  allocCtor := .bit1 (.bit0 (.bit1 (.bit1 .one)))
  ctorSet := .bit0 (.bit1 (.bit1 (.bit1 .one)))

/-- The program input of the Clight1 `lean_box` of LP64, `lean_int64_to_int` and
`lean_int64_to_int_sint`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (ids.int64ToInt, .function (.internal
        (clight1Int64ToIntFunction (InlineHeaderClight.objectPointerType headerIds) ids))),
      (sintId, .function (.internal
        (clight1Int64ToIntSintFunction (InlineHeaderClight.objectPointerType headerIds) ids arg)))]
  publicNames := []
  main := sintId

/-- The checked program of `testInput`. -/
def testProgram : CheckedProgram where
  input := testInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `computes_int64ToIntSint_small`.** At every runtime,
`lean_int64_to_int_sint` of `testProgram` has an execution returning
`taggedWord (intPayload x.toInt)` on the word `x.toUInt64` of every `x : Int64` whose `Int` is
`IntSmall`. The statement is `Computes`: for every initial memory there exists a final memory
preserving its existing blocks such that, for every continuation, some finite execution returns the
stated value to `continuation.callContinuation` in that final memory. -/
theorem int64ToIntSint_computes (runtime : Interface) {x : Int64} (small : IntSmall x.toInt) :
    Computes testProgram runtime
      (clight1Int64ToIntSintFunction (InlineHeaderClight.objectPointerType headerIds) ids arg)
      [.long x.toUInt64] (.long (taggedWord (intPayload x.toInt))) :=
  computes_int64ToIntSint_small boxIds (by decide) ⟨by decide, .tail _ (.head _), by decide⟩
    ⟨by decide, .head _, by decide⟩ rfl small

/-- The instance of `int64ToIntSint_computes` at `x = -1000`: its `Int` is `IntSmall`. -/
theorem int64ToIntSint_computes_negative (runtime : Interface) :
    Computes testProgram runtime
      (clight1Int64ToIntSintFunction (InlineHeaderClight.objectPointerType headerIds) ids arg)
      [.long (-1000 : Int64).toUInt64] (.long (taggedWord (intPayload (-1000 : Int64).toInt))) :=
  int64ToIntSint_computes runtime (by decide)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms int64ToIntSint_computes int64ToIntSint_computes_negative

end LeanCodegenTest.Header.Int64SintSmall
