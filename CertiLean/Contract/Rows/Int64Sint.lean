/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.Arith
public import CertiLean.Runtime.Header.Inline.Int64SintDefinitions

/-!
# The execution of `lean_int64_to_int_sint` and `lean_isize_to_int` on a small `Int`

The header rows of `Int64.toInt` (`lean_int64_to_int_sint`, lean.h:2945-2948, Lean 4.37.0) and
`ISize.toInt` (`lean_isize_to_int`, lean.h:3087-3090) for the Clight1 body
`IntArithClight.clight1LongToIntFunction`:

* `ofNat_toInt_emod`: the `int64_t` word `UInt64.ofNat (x.toInt % 2 ^ 64).toNat` of the `Int` of
  an `Int64` `x` is the word `x.toUInt64` of `x`;
* `computes_longToInt_small`: on the word of every `x : Int64` whose `Int` is between `-2 ^ 31`
  and `2 ^ 31` (`Source.Model.IntSmall`), both functions have an execution returning the scalar
  object `taggedWord (intPayload x.toInt)`, at every program whose `lean_int64_to_int` is
  `IntArithClight.clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64 (`CallTarget`s) and
  at every runtime. `lean_big_int64_to_int` is not called.

`IntArithBig.longToInt_callReturn` uses this result on the small branch.
For larger integers the same functions call `lean_big_int64_to_int`
(`LEAN_EXPORT`, lean.h:1943) under its runtime contract.

Here a call *has an execution returning* a value when it `Computes` that value: for every initial
memory there exists a final memory preserving its existing blocks such that, for every continuation,
some finite execution returns the stated value to `continuation.callContinuation` in that final
memory. Nothing is said about the other executions.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntArith

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Identifiers clight1Int64ToIntFunction
  clight1LongToIntFunction longArgument)
open CertiLean.Source.Model (IntSmall intPayload)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

/-- The `int64_t` word of the `Int` of an `Int64` `x` (`UInt64.ofNat (x.toInt % 2 ^ 64).toNat`,
the argument of `computes_int64ToInt_small`) is the word `x.toUInt64` of `x`. -/
theorem ofNat_toInt_emod (x : Int64) : UInt64.ofNat (x.toInt % 2 ^ 64).toNat = x.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  rw [toBitVec_ofNat_emod]
  exact BitVec.ofInt_toInt

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_int64_to_int_sint` and `lean_isize_to_int` on a small `Int`.** The Clight1
`lean_int64_to_int_sint` (lean.h:2945-2948), or `lean_isize_to_int` (lean.h:3087-3090) when `widen`
(`IntArithClight.clight1LongToIntFunction`), at `ids`
and a local `arg` that is not the parameter, whose `lean_int64_to_int` at `ids.int64ToInt` is
`clight1Int64ToIntFunction` over the Clight1 `lean_box` of LP64 (`boxIds`, `boxPointer`), has an
execution returning, on the word `x.toUInt64` of every `x : Int64` whose `Int` is `IntSmall`, the
scalar object `taggedWord (intPayload x.toInt)`, at every program with these call targets and every
runtime: `(int64_t)a` keeps the word, and `lean_int64_to_int` boxes it
(`computes_int64ToInt_small`). The statement is `Computes`: for every initial memory there exists a
final memory preserving its existing blocks such that, for every continuation, some finite execution
returns the stated value to `continuation.callContinuation` in that final memory. -/
theorem computes_longToInt_small {widen : Bool} {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers} {arg : Clight.Ident}
    (boxIds : InitializationHeaderClight.Identifiers)
    (argument_ne_arg : ids.argument ≠ arg)
    (int64ToIntTarget : CallTarget program
      (clight1LongToIntFunction widen (objectPointer headerIds) ids arg) ids.int64ToInt
      (clight1Int64ToIntFunction (objectPointer headerIds) ids))
    (boxTarget : CallTarget program (clight1Int64ToIntFunction (objectPointer headerIds) ids)
      ids.box (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (boxPointer : InitializationHeaderClight.objectPointerType LP64ClightContext.context =
      objectPointer headerIds)
    {x : Int64} (small : IntSmall x.toInt) :
    Computes program runtime (clight1LongToIntFunction widen (objectPointer headerIds) ids arg)
      [.long x.toUInt64] (.long (taggedWord (intPayload x.toInt))) := by
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.argument, ScalarClight.uint64Type)] [.long x.toUInt64]
      ids.argument ScalarClight.uint64Type = some (.long x.toUInt64) :=
    declaredParameterValue?_cons_self [] [] rfl
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(ids.argument, ScalarClight.uint64Type)] [.long x.toUInt64])
    (by simpa [clight1LongToIntFunction] using argument_ne_arg)
    (fun _ member => by cases List.mem_singleton.mp member; exact .long _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.next (.assign (u := .long x.toUInt64) (v := .long x.toUInt64)
    (by simp [clight1LongToIntFunction]) rfl
    (fun memory => by simp only [evalExpr?, argumentRead]; rfl)
    (fun _ => rfl) (.next ?_))))
  refine .sequence (.sequence (.next (.call int64ToIntTarget
    (vs := [.long (UInt64.ofNat (x.toInt % 2 ^ 64).toNat)])
    (fun memory => by
      show evalArgs? _ _ _ _ [longArgument widen arg] [ScalarClight.signedLongType] = _
      cases widen <;>
        simp only [longArgument, evalArgs?, evalExpr?, setVariable, ↓reduceIte, ofNat_toInt_emod,
          Bool.false_eq_true] <;>
        rfl)
    (computes_int64ToInt_small boxIds boxTarget boxPointer small) (.next ?_))))
  refine .tail fun memory => ?_
  simp [execStmt?, evalExpr?, TempEnvironment.set]
  rfl

end CertiLean.Tactic.Header.IntArith
