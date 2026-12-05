/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.Int64SintDefinitions
import LeanCodegen.Tactic.Header.IntArith

/-!
# The execution of `lean_int64_to_int_sint` on an `Int64` with a small `Int`

The header row of `Int64.toInt` (`lean_int64_to_int_sint`, lean.h:2815-2818, Lean 4.35.0) for the
Clight1 body `IntArithClight.clight1Int64ToIntSintFunction`:

* `ofNat_toInt_emod`: the `int64_t` word `UInt64.ofNat (x.toInt % 2 ^ 64).toNat` of the `Int` of
  an `Int64` `x` is the word `x.toUInt64` of `x`;
* `computes_int64ToIntSint_small`: on the word of every `x : Int64` whose `Int` is between `-2 ^ 31`
  and `2 ^ 31` (`Source.Model.IntSmall`), the function has an execution returning the scalar object
  `taggedWord (intPayload x.toInt)`, at every program whose `lean_int64_to_int` is
  `IntArithClight.clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64 (`CallTarget`s) and
  at every runtime. `lean_big_int64_to_int` is not called.

The `IntSmall` premise is the scope of the row: on a larger `Int` the function calls the runtime's
`lean_big_int64_to_int` (`LEAN_EXPORT`, lean.h:1845), and the row says nothing. The row holds for
every program and runtime with these call targets, not for one example. No dispatcher node takes
it yet, and the lowering (`ToClight`) does not emit the body yet.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

namespace LeanCodegen.Tactic.Header.IntArith

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.IntArithClight (Identifiers clight1Int64ToIntFunction
  clight1Int64ToIntSintFunction)
open LeanCodegen.Source.Model (IntSmall intPayload)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- The `int64_t` word of the `Int` of an `Int64` `x` (`UInt64.ofNat (x.toInt % 2 ^ 64).toNat`,
the argument of `computes_int64ToInt_small`) is the word `x.toUInt64` of `x`. -/
theorem ofNat_toInt_emod (x : Int64) : UInt64.ofNat (x.toInt % 2 ^ 64).toNat = x.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  rw [toBitVec_ofNat_emod]
  exact BitVec.ofInt_toInt

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_int64_to_int_sint` on an `Int64` with a small `Int`.** The Clight1
`lean_int64_to_int_sint` (`IntArithClight.clight1Int64ToIntSintFunction`, lean.h:2815-2818) at `ids`
and a local `arg` that is not the parameter, whose `lean_int64_to_int` at `ids.int64ToInt` is
`clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64 (`boxIds`, `boxPointer`), has an
execution returning, on the word `x.toUInt64` of every `x : Int64` whose `Int` is `IntSmall`, the
scalar object `taggedWord (intPayload x.toInt)`, at every program with these call targets and every
runtime: `(int64_t)a` keeps the word, and `lean_int64_to_int` boxes it
(`computes_int64ToInt_small`). The statement is `Computes`: for every initial memory there exists a
final memory preserving its existing blocks such that, for every continuation, some finite execution
returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem computes_int64ToIntSint_small {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} {arg : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (argument_ne_arg : ids.argument ≠ arg)
    (int64ToIntTarget : CallTarget program
      (clight1Int64ToIntSintFunction (objectPointer headerIds) ids arg) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    {x : Int64} (small : IntSmall x.toInt) :
    Computes program runtime (clight1Int64ToIntSintFunction (objectPointer headerIds) ids arg)
      [.long x.toUInt64] (.long (taggedWord (intPayload x.toInt))) := by
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, ScalarClight.uint64Type)] [.long x.toUInt64]
      ids.argument ScalarClight.uint64Type = some (.long x.toUInt64) :=
    declaredParameterValue?_cons_self [] [] rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, ScalarClight.uint64Type)] [.long x.toUInt64])
    (by simpa [clight1Int64ToIntSintFunction] using argument_ne_arg)
    (fun _ member => by cases List.mem_singleton.mp member; exact .long _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.next (.assign (u := .long x.toUInt64) (v := .long x.toUInt64)
    (by simp [clight1Int64ToIntSintFunction]) rfl
    (fun memory => by simp only [evalExpr?, argumentRead]; rfl)
    (fun _ => rfl) (.next ?_))))
  refine .sequence (.sequence (.next (.call int64ToIntTarget
    (vs := [.long (UInt64.ofNat (x.toInt % 2 ^ 64).toNat)])
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable arg ScalarClight.signedLongType]
        [ScalarClight.signedLongType] = _
      simp only [evalArgs?, evalExpr?, setVariable, ↓reduceIte, ofNat_toInt_emod]
      rfl)
    (computes_int64ToInt_small boxIds boxTarget boxPointer small) (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

end LeanCodegen.Tactic.Header.IntArith
