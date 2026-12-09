/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.CallSite
import LeanCodegen.Runtime.Contract.NatCompare
import LeanCodegen.Tactic.Header.UnboxCall

/-!
# The `Nat` and `Int` comparisons on two small tagged words, at a runtime with only the
`lean_is_scalar` layer

`computes_intDec_small` states that the Clight1 `lean_int_dec_eq`, `lean_int_dec_lt` and
`lean_int_dec_le` (`NatCompareClight.clight1DecFunction`, lean.h:2077-2103, :2124-2128, behind the
externs `Int.decEq`, `Int.decLt` and `Int.decLe`), run by the concrete model on the scalar objects
`taggedWord (intPayload a)` and `taggedWord (intPayload b)` of two `Int`s `a` and `b` between
`-2 ^ 31` and `2 ^ 31` (`Source.Model.IntSmall`), return the C `uint8_t` of `c.test a b`.
`computes_natDec_small` states the same of `lean_nat_dec_eq`, `lean_nat_dec_lt` and
`lean_nat_dec_le` (lean.h:1734-1778) on the scalar objects `taggedWord m` and `taggedWord n` of
two `Nat`s below `Source.Model.bound`. Both hold at every runtime that includes the adapted
`lean_is_scalar` (`IsScalarRuntimeLayer.Includes`) and in every program in which
`lean_is_scalar` is that adapted external, the `dec` wrapper calls the comparison
`clight1CompareFunction` of `c`, and, for the `Int` orders (fast path `.int`),
`lean_scalar_to_int` is `clight1ScalarToIntFunction` and `lean_unbox` the inline header's body
`Clight1Header.unboxFunction`. `computes_scalarToIntAt_of_unboxCall` runs `lean_scalar_to_int`
at either header's `lean_unbox` (`Unbox.UnboxCall`), so the contract route takes it too. The
contracts of the slow paths (`lean_nat_big_eq`,
`lean_int_big_lt`, ...) and of `lean_unbox` are not assumed: on two tagged words the slow path is
not called, and the call of `lean_unbox` is the header's body by `Unbox.computes_unbox`. The
premises that stay are the runtime premise `IsScalarRuntimeLayer.Includes runtime`, the call
targets of the program and the distinct names of the parameters (and of the two `int`
temporaries of `lean_int_lt` and `lean_int_le`). The theorems are the small branch only (no heap
object). `computes_natTest_small` is `computes_natDec_small` with the result `natTest c m n`, the
`Bool` of `Nat.decEq`, `Nat.decLt` or `Nat.decLe` (`natTest_eq_test`). The call route takes
`computes_intDec_small` and `computes_natTest_small` as the rows of the nodes of the comparisons at
the dispatcher (`Tactic.Codegen.Calls.intDecDispatcherNodes` and
`Tactic.Codegen.Calls.natDecDispatcherNodes`).

The proofs run the bodies by `computes_of_callsReturn_reader` at the reader
`declaredParameterValue?` (the parameters `a1` and `a2` are `lean_object *`): in
`callsReturn_compare_scalars` the two calls of `lean_is_scalar` by `CallsReturn.external` and the
`&&` and the `if` by `CallsReturn.setTemp` and `CallsReturn.ifThenElse`; the fast path on the two
words (`computes_compare_word`) or on the two `int`s of `lean_scalar_to_int`
(`computes_compare_int`, with `computes_scalarToInt`) by `execStmt?` and
`Contract.NatComparison.binary_long` / `binary_int`; the `dec` wrapper by `CallsReturn.call`
(`computes_dec_tagged`). `computes_dec_of_read` turns the C comparison of the two words
(`NatComparison.wordTest`) into `c.test` of the numbers a ghost reads
(`Contract.NatComparison.wordTest_of_read`). `Runtime.Contract.NatCompare.dec_callReturn` is the
same run under the contracts of the slow paths, on every two values a ghost reads.
-/

namespace LeanCodegen.Tactic.Header.NatCompare

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.CompCert.V318.Concrete.Runtime.Contract (NatComparison)
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.EmitC.NatCompareClight (Identifiers FastPath clight1CompareFunction
  clight1DecFunction clight1ScalarToIntFunction fastStatement parameters)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {headerIds : InlineHeaderClight.Identifiers}

/-- The `lean_object *` of `headerIds` is a type that `Program.declarationTypeBEq` compares with
itself, so `declaredParameterValue?` reads the parameters of that type. -/
theorem objectPointerType_declarationTypeBEq (headerIds : InlineHeaderClight.Identifiers) :
    Program.declarationTypeBEq (objectPointer headerIds)
      (objectPointer headerIds) = true := by
  simp [Program.declarationTypeBEq, InlineHeaderClight.objectPointerType,
    ProjectionHeaderClight.objectPointerType, ProjectionHeaderClight.objectType]

/-- `declaredParameterValue?` at the two `lean_object *` parameters `a1` and `a2` of a
comparison (`NatCompareClight.parameters`) and the arguments `[x, y]` reads `x` at `a1` and, as
the two names differ, `y` at `a2`. -/
theorem declaredParameterValue?_parameters {V : Type} {ids : Identifiers}
    (first_ne_second : ids.first ≠ ids.second) (x y : V) :
    declaredParameterValue? (parameters (objectPointer headerIds) ids)
        [x, y] ids.first (objectPointer headerIds) = some x ∧
      declaredParameterValue? (parameters (objectPointer headerIds) ids)
        [x, y] ids.second (objectPointer headerIds) = some y := by
  have different : decide (ids.first = ids.second) = false := decide_eq_false first_ne_second
  refine ⟨declaredParameterValue?_cons_self _ _ (objectPointerType_declarationTypeBEq headerIds),
    ?_⟩
  simp only [declaredParameterValue?, parameters, List.zip_cons_cons, List.zip_nil_left,
    List.find?_cons, different, Bool.false_and, decide_true, Bool.true_and,
    objectPointerType_declarationTypeBEq, Option.map_some]

/-- **`lean_scalar_to_int` and `lean_scalar_to_int64` on a word, at every return type and at
either header.** In every program whose `lean_unbox` at `unbox` is the inline header's body or
the external of the contract header (`Unbox.UnboxCall`), the Clight1 body
`clight1ScalarToIntFunction` over the `lean_object *` of `headerIds` at the return type
`returnType` returns, on every word `w`, the value `result` that the model's conversion `cast`
gives from the `int` of the low 32 bits of `w >>> 1` (`(int)(unsigned)lean_unbox(a)`) to
`returnType` (the `return` statement converts its `int` to the return type). -/
theorem computes_scalarToIntAt_of_unboxCall {unbox first temporary : Clight.Ident}
    {returnType : Clight.CType}
    (unboxCall : Unbox.UnboxCall program runtime
      (clight1ScalarToIntFunction (objectPointer headerIds) unbox first temporary returnType)
      unbox (objectPointer headerIds))
    (w : UInt64) {result : (clightModel program runtime).Value}
    (cast : ∀ memory, (clightModel program runtime).cast (.int (Word64.lowWord (w >>> 1)))
      ScalarClight.signedIntType returnType memory = some result) :
    Computes program runtime
      (clight1ScalarToIntFunction (objectPointer headerIds) unbox first temporary returnType)
      [.long w] result := by
  have argumentRead : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(first, objectPointer headerIds)] [.long w]
      first (objectPointer headerIds) = some (.long w) :=
    declaredParameterValue?_cons_self [] [] (objectPointerType_declarationTypeBEq headerIds)
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? [(first, objectPointer headerIds)]
      [.long w])
    (by simp [clight1ScalarToIntFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.next (.ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => rfl) (fun _ => rfl) ?_))
  refine .sequence (.sequence (.next (unboxCall.callsReturn
    (fun memory => by
      show evalArgs? _ _ _ _
        [.variable first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, argumentRead]; rfl)
    (.next ?_))))
  refine .tail fun memory => ?_
  have value : evalExpr? (clightModel program runtime)
      (declaredParameterValue? [(first, objectPointer headerIds)] [.long w])
      (temps.set temporary (.long (w >>> 1))) memory
      (.cast (.cast (.tempVariable temporary ScalarClight.uint64Type) ScalarClight.uint32Type)
        ScalarClight.signedIntType) = some (.int (Word64.lowWord (w >>> 1))) := by
    simp [evalExpr?, TempEnvironment.set]
    rfl
  simp only [execStmt?, value, Clight.Expr.typeOf, clight1ScalarToIntFunction]
  exact congrArg (Option.map Outcome.returned) (cast memory)

/-- **`lean_scalar_to_int` and `lean_scalar_to_int64` on a word, at every return type.** In every
program whose `lean_unbox` at `unbox` is the inline header's body
`Clight1Header.unboxFunction headerIds` (`CallTarget`), the Clight1 body
`clight1ScalarToIntFunction` over the `lean_object *` of `headerIds` at the return type
`returnType` returns, on every word `w`, the value `result` that the model's conversion `cast`
gives from the `int` of the low 32 bits of `w >>> 1`: `computes_scalarToIntAt_of_unboxCall` at
`Unbox.UnboxCall.internal`. -/
theorem computes_scalarToIntAt {unbox first temporary : Clight.Ident} {returnType : Clight.CType}
    (unboxTarget : CallTarget program
      (clight1ScalarToIntFunction (objectPointer headerIds) unbox first temporary returnType)
      unbox (Clight1Header.unboxFunction headerIds))
    (w : UInt64) {result : (clightModel program runtime).Value}
    (cast : ∀ memory, (clightModel program runtime).cast (.int (Word64.lowWord (w >>> 1)))
      ScalarClight.signedIntType returnType memory = some result) :
    Computes program runtime
      (clight1ScalarToIntFunction (objectPointer headerIds) unbox first temporary returnType)
      [.long w] result :=
  computes_scalarToIntAt_of_unboxCall (.internal rfl unboxTarget) w cast

/-- **`lean_scalar_to_int` on a word.** In every program whose `lean_unbox` at `unbox` is the
inline header's body `Clight1Header.unboxFunction headerIds` (`CallTarget`), the Clight1
`lean_scalar_to_int` (`clight1ScalarToIntFunction`, lean.h:1871-1877) over the `lean_object *` of
`headerIds` returns, on every word `w`, the `int` of the low 32 bits of `w >>> 1`
(`(int)(unsigned)lean_unbox(a)`): `computes_scalarToIntAt` at the return type `int`. -/
theorem computes_scalarToInt {unbox first temporary : Clight.Ident}
    (unboxTarget : CallTarget program
      (clight1ScalarToIntFunction (objectPointer headerIds) unbox first
        temporary) unbox (Clight1Header.unboxFunction headerIds))
    (w : UInt64) :
    Computes program runtime
      (clight1ScalarToIntFunction (objectPointer headerIds) unbox first
        temporary)
      [.long w] (.int (Word64.lowWord (w >>> 1))) :=
  computes_scalarToIntAt unboxTarget w fun _ => rfl

variable {ids : Identifiers}

/-- **The `lean_is_scalar` tests of a comparison on two tagged words.** In every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external, at every runtime that includes the
adapted `lean_is_scalar`, the body of the Clight1 comparison `clight1CompareFunction` on two odd
words `wx` and `wy` (their parameters `a1` and `a2` differ) returns every value `w` that its fast
path `fastStatement` returns from every temporaries: both calls of `lean_is_scalar` return `1`,
so the `&&` and the `if` take the fast path. -/
theorem callsReturn_compare_scalars {fastPath : FastPath} {operation : Clight.BinaryOperation}
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction fastPath operation (objectPointer headerIds)
        ids) ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds]
      AdaptedHeader.uint8Type Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    {wx wy : UInt64} (oddX : wx % 2 = 1) (oddY : wy % 2 = 1)
    {w : (clightModel program runtime).Value}
    (fast : ∀ temps, CallsReturn program runtime
      (clight1CompareFunction fastPath operation (objectPointer headerIds)
        ids)
      (declaredParameterValue? (parameters (objectPointer headerIds) ids)
        [.long wx, .long wy])
      (fastStatement fastPath operation (objectPointer headerIds) ids
        (.variable ids.first (objectPointer headerIds))
        (.variable ids.second (objectPointer headerIds))) [] temps w)
    (temps : TempEnvironment (clightModel program runtime)) :
    CallsReturn program runtime
      (clight1CompareFunction fastPath operation (objectPointer headerIds)
        ids)
      (declaredParameterValue? (parameters (objectPointer headerIds) ids)
        [.long wx, .long wy])
      (clight1CompareFunction fastPath operation (objectPointer headerIds)
        ids).body [] temps w := by
  obtain ⟨readFirst, readSecond⟩ := declaredParameterValue?_parameters
    (V := (clightModel program runtime).Value) (headerIds := headerIds) first_ne_second
    (.long wx) (.long wy)
  refine .sequence (.sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, readFirst]; rfl)
    (fun memory => ⟨_, memory, .refl memory, isScalar.call (.tagged oddX)⟩) (.next ?_)))))
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]) (fun _ => rfl) ?_
  refine .sequence (.sequence (.next (.external isScalarTarget
    (fun memory => by simp only [evalArgs?, evalExpr?, readSecond]; rfl)
    (fun memory => ⟨_, memory, .refl memory, isScalar.call (.tagged oddY)⟩) (.next ?_))))
  refine .setTemp (u := .int (UInt32.ofNat 1))
    (fun _ => by simp [evalExpr?, setOptionalTemp, TempEnvironment.set]; rfl) (.next ?_)
  refine .ifThenElse (u := .int (UInt32.ofNat 1)) (decision := true)
    (fun _ => by simp [evalExpr?, TempEnvironment.set]) (fun _ => rfl) ?_
  exact fast _

/-- **A `Nat` comparison or `lean_int_eq` on two tagged words.** For a comparison `c` whose fast
path is on the two words (`c.fastPath = .word`: `lean_nat_eq`, `lean_nat_lt`, `lean_nat_le` and
`lean_int_eq`), in every program whose `lean_is_scalar` at `ids.isScalar` is the adapted
external, at every runtime that includes the adapted `lean_is_scalar`, the Clight1 comparison
returns, on two odd words `wx` and `wy`, the C `bool` of the comparison of the two words
(`NatComparison.wordTest`), when its parameters `a1` and `a2` differ. -/
theorem computes_compare_word (c : NatComparison) (word : c.fastPath = .word)
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction .word c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    {wx wy : UInt64} (oddX : wx % 2 = 1) (oddY : wy % 2 = 1) :
    Computes program runtime
      (clight1CompareFunction .word c.operation (objectPointer headerIds) ids)
      [.long wx, .long wy] (.int (if c.wordTest wx wy then 1 else 0)) := by
  obtain ⟨readFirst, readSecond⟩ := declaredParameterValue?_parameters
    (V := (clightModel program runtime).Value) (headerIds := headerIds) first_ne_second
    (.long wx) (.long wy)
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? (parameters (objectPointer headerIds) ids) [.long wx, .long wy])
    (by simpa [clight1CompareFunction, parameters] using first_ne_second)
    (fun _ member => by
      simp only [clight1CompareFunction, parameters, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
    (callsReturn_compare_scalars isScalarTarget isScalar first_ne_second oddX oddY
      fun temps => ?_)
  refine .sequence (.next (.tail fun memory => ?_))
  have compare : (clightModel program runtime).binary c.operation
      (.long wx) (objectPointer headerIds) (.long wy) (objectPointer headerIds) memory =
        some (Scalar.valueOfBool (c.wordTest wx wy)) :=
    Contract.NatComparison.binary_long program runtime c word wx wy memory
  simp only [execStmt?, evalExpr?, readFirst, readSecond, Clight.Expr.typeOf, compare]
  cases c.wordTest wx wy <;> rfl

/-- **`lean_int_lt` or `lean_int_le` on two tagged words.** For a comparison `c` whose fast path
is on the two `int`s of `lean_scalar_to_int` (`c.fastPath = .int`), in every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external, whose `lean_scalar_to_int` at
`ids.scalarToInt` is `clight1ScalarToIntFunction` and whose `lean_unbox` at `ids.unbox` is the
inline header's body, at every runtime that includes the adapted `lean_is_scalar`, the Clight1
comparison returns, on two odd words `wx` and `wy`, the C `bool` of `c.wordTest wx wy`, when its
parameters differ and its two `int` temporaries differ. -/
theorem computes_compare_int (c : NatComparison) (int : c.fastPath = .int)
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction .int c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToIntTarget : CallTarget program
      (clight1CompareFunction .int c.operation (objectPointer headerIds) ids) ids.scalarToInt
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary))
    (unboxTarget : CallTarget program
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    (firstInt_ne_secondInt : ids.firstIntTemporary ≠ ids.secondIntTemporary)
    {wx wy : UInt64} (oddX : wx % 2 = 1) (oddY : wy % 2 = 1) :
    Computes program runtime (clight1CompareFunction .int c.operation (objectPointer headerIds) ids)
      [.long wx, .long wy] (.int (if c.wordTest wx wy then 1 else 0)) := by
  obtain ⟨readFirst, readSecond⟩ := declaredParameterValue?_parameters
    (V := (clightModel program runtime).Value) (headerIds := headerIds) first_ne_second
    (.long wx) (.long wy)
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? (parameters (objectPointer headerIds) ids) [.long wx, .long wy])
    (by simpa [clight1CompareFunction, parameters] using first_ne_second)
    (fun _ member => by
      simp only [clight1CompareFunction, parameters, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue?
    (callsReturn_compare_scalars isScalarTarget isScalar first_ne_second oddX oddY
      fun temps => ?_)
  refine .sequence (.sequence (.sequence (.next (.call scalarToIntTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, readFirst]; rfl)
    (computes_scalarToInt unboxTarget wx) (.next (.call scalarToIntTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, readSecond]; rfl)
    (computes_scalarToInt unboxTarget wy) (.next ?_)))))))
  refine .tail fun memory => ?_
  have compare := Contract.NatComparison.binary_int program runtime c int wx wy memory
  simp only [execStmt?, evalExpr?, TempEnvironment.set, Clight.Expr.typeOf, firstInt_ne_secondInt,
    compare, ↓reduceIte]
  cases c.wordTest wx wy <;> rfl

/-- **A comparison on two tagged words.** `computes_compare_word` or `computes_compare_int` by the
fast path of `c`: the Clight1 comparison of `c` returns, on two odd words `wx` and `wy`, the C
`bool` of `c.wordTest wx wy`. The premises on `lean_scalar_to_int`, `lean_unbox` and the two `int`
temporaries are needed only when the fast path of `c` is `.int`. -/
theorem computes_compare_tagged (c : NatComparison)
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToIntTarget : c.fastPath = .int → CallTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.scalarToInt
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary))
    (unboxTarget : c.fastPath = .int → CallTarget program
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    (firstInt_ne_secondInt : c.fastPath = .int → ids.firstIntTemporary ≠ ids.secondIntTemporary)
    {wx wy : UInt64} (oddX : wx % 2 = 1) (oddY : wy % 2 = 1) :
    Computes program runtime
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids)
      [.long wx, .long wy] (.int (if c.wordTest wx wy then 1 else 0)) := by
  cases c
  case intLt | intLe =>
    exact computes_compare_int _ rfl isScalarTarget (scalarToIntTarget rfl) (unboxTarget rfl)
      isScalar first_ne_second (firstInt_ne_secondInt rfl) oddX oddY
  all_goals exact computes_compare_word _ rfl isScalarTarget isScalar first_ne_second oddX oddY

/-- **A `dec` wrapper on two tagged words.** In every program whose `dec` wrapper
`clight1DecFunction` calls the comparison of `c` at `ids.compare` and that satisfies the premises
of `computes_compare_tagged`, at every runtime that includes the adapted `lean_is_scalar`, the
Clight1 `lean_nat_dec_eq`, `lean_nat_dec_lt`, `lean_nat_dec_le`, `lean_int_dec_eq`,
`lean_int_dec_lt` or `lean_int_dec_le` of `c` returns, on two odd words `wx` and `wy`, the
`uint8_t` of `c.wordTest wx wy`. -/
theorem computes_dec_tagged (c : NatComparison)
    (compareTarget : CallTarget program (clight1DecFunction (objectPointer headerIds) ids)
      ids.compare (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids))
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToIntTarget : c.fastPath = .int → CallTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.scalarToInt
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary))
    (unboxTarget : c.fastPath = .int → CallTarget program
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    (firstInt_ne_secondInt : c.fastPath = .int → ids.firstIntTemporary ≠ ids.secondIntTemporary)
    {wx wy : UInt64} (oddX : wx % 2 = 1) (oddY : wy % 2 = 1) :
    Computes program runtime (clight1DecFunction (objectPointer headerIds) ids)
      [.long wx, .long wy] (.int (if c.wordTest wx wy then 1 else 0)) := by
  obtain ⟨readFirst, readSecond⟩ := declaredParameterValue?_parameters
    (V := (clightModel program runtime).Value) (headerIds := headerIds) first_ne_second
    (.long wx) (.long wy)
  refine computes_of_callsReturn_reader
    (var := declaredParameterValue? (parameters (objectPointer headerIds) ids) [.long wx, .long wy])
    (by simpa [clight1DecFunction, parameters] using first_ne_second)
    (fun _ member => by
      simp only [clight1DecFunction, parameters, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl <;> exact .pointer _ _) rfl
    ⟨fun _ => rfl, fun _ => rfl, trivial⟩ member_of_declaredParameterValue? fun temps => ?_
  refine .sequence (.sequence (.next (.call compareTarget
    (fun memory => by
      show evalArgs? _ _ _ _ [.variable ids.first (objectPointer headerIds),
          .variable ids.second (objectPointer headerIds)]
        [objectPointer headerIds, objectPointer headerIds] = _
      simp only [evalArgs?, evalExpr?, readFirst, readSecond]; rfl)
    (computes_compare_tagged c isScalarTarget scalarToIntTarget unboxTarget isScalar
      first_ne_second firstInt_ne_secondInt oddX oddY) (.next ?_))))
  refine .tail fun memory => ?_
  simp only [execStmt?, evalExpr?, TempEnvironment.set, Clight.Expr.typeOf, ↓reduceIte]
  cases c.wordTest wx wy <;> rfl

/-- **A `dec` wrapper on two words a ghost reads.** Under the premises of `computes_dec_tagged`,
when the ghost `ghost` reads the words `wx` and `wy` at `memory` as the numbers `a` and `b` of the
domain of `c` (`NumberDomain.read`; both are then tagged words), the Clight1 `dec` wrapper of `c`
returns, on the two words, the `uint8_t` of `c.test a b`. -/
theorem computes_dec_of_read (c : NatComparison)
    (compareTarget : CallTarget program (clight1DecFunction (objectPointer headerIds) ids)
      ids.compare (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids))
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToIntTarget : c.fastPath = .int → CallTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.scalarToInt
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary))
    (unboxTarget : c.fastPath = .int → CallTarget program
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    (firstInt_ne_secondInt : c.fastPath = .int → ids.firstIntTemporary ≠ ids.secondIntTemporary)
    {ghost : MpzGhost} {memory : Memory.State} {wx wy : UInt64} {a b : Int}
    (readX : c.domain.read ghost memory (.long wx) = some a)
    (readY : c.domain.read ghost memory (.long wy) = some b) :
    Computes program runtime (clight1DecFunction (objectPointer headerIds) ids)
      [.long wx, .long wy] (.int (if c.test a b then 1 else 0)) := by
  have odd : ∀ {w : UInt64} {i : Int}, c.domain.read ghost memory (.long w) = some i →
      w % 2 = 1 := fun found => by
    rcases Contract.NatComparison.read_shape found with ⟨_, same, odd⟩ | ⟨_, same⟩
    · cases same
      exact odd
    · cases same
  rw [← Contract.NatComparison.wordTest_of_read c readX readY]
  exact computes_dec_tagged c compareTarget isScalarTarget scalarToIntTarget unboxTarget isScalar
    first_ne_second firstInt_ne_secondInt (odd readX) (odd readY)

/-- Every ghost reads the scalar object `taggedWord (intPayload i)` of an `Int` `i` between
`-2 ^ 31` and `2 ^ 31` (`Source.Model.IntSmall`, `lean_box((unsigned)i)`) as `i`, at every
memory. -/
theorem intOf_taggedWord (ghost : MpzGhost) (memory : Memory.State) {i : Int}
    (small : Source.Model.IntSmall i) :
    ghost.intOf memory (.long (taggedWord (Source.Model.intPayload i))) = some i := by
  have fits := Source.Model.intPayload_lt i
  have below : Source.Model.intPayload i < Source.Model.bound := by
    have bound : Source.Model.bound = 2 ^ 63 := rfl
    omega
  have half : (taggedWord (Source.Model.intPayload i)).toNat / 2 = Source.Model.intPayload i := by
    rw [MpzGhost.taggedWord_toNat below]
    omega
  simp only [MpzGhost.intOf]
  rw [half, ite_eq_left ⟨MpzGhost.taggedWord_odd below, fits⟩,
    Source.Model.intOfPayload_intPayload small]

/-- **`lean_int_dec_eq`, `lean_int_dec_lt` and `lean_int_dec_le` on two small `Int`s.** For an
`Int` comparison `c` (`c.domain = .int`), in every program whose `dec` wrapper calls the
comparison of `c` at `ids.compare`, whose `lean_is_scalar` at `ids.isScalar` is the adapted
external and, when the fast path of `c` is `.int`, whose `lean_scalar_to_int` at `ids.scalarToInt`
is `clight1ScalarToIntFunction` and whose `lean_unbox` at `ids.unbox` is the inline header's body,
at every runtime that includes the adapted `lean_is_scalar`, the Clight1 `dec` wrapper of `c` over
the `lean_object *` of `headerIds` returns, on the scalar objects of two `Int`s `a` and `b`
between `-2 ^ 31` and `2 ^ 31`, the `uint8_t` of `c.test a b`, when its parameters differ and,
for the fast path `.int`, its two `int` temporaries differ. -/
theorem computes_intDec_small (c : NatComparison) (int : c.domain = .int)
    (compareTarget : CallTarget program (clight1DecFunction (objectPointer headerIds) ids)
      ids.compare (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids))
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (scalarToIntTarget : c.fastPath = .int → CallTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.scalarToInt
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary))
    (unboxTarget : c.fastPath = .int → CallTarget program
      (clight1ScalarToIntFunction (objectPointer headerIds) ids.unbox ids.first ids.callTemporary)
      ids.unbox (Clight1Header.unboxFunction headerIds))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    (firstInt_ne_secondInt : c.fastPath = .int → ids.firstIntTemporary ≠ ids.secondIntTemporary)
    {a b : Int} (smallA : Source.Model.IntSmall a) (smallB : Source.Model.IntSmall b) :
    Computes program runtime (clight1DecFunction (objectPointer headerIds) ids)
      [.long (taggedWord (Source.Model.intPayload a)),
        .long (taggedWord (Source.Model.intPayload b))]
      (.int (if c.test a b then 1 else 0)) :=
  computes_dec_of_read c compareTarget isScalarTarget scalarToIntTarget unboxTarget isScalar
    first_ne_second firstInt_ne_secondInt (ghost := ⟨fun _ _ => none⟩) (memory := Memory.empty)
    (by rw [int]; exact intOf_taggedWord ⟨fun _ _ => none⟩ Memory.empty smallA)
    (by rw [int]; exact intOf_taggedWord ⟨fun _ _ => none⟩ Memory.empty smallB)

/-- **`lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le` on two small `Nat`s.** For a
`Nat` comparison `c` (`c.domain = .nat`, fast path on the two words), in every program whose `dec`
wrapper calls the comparison of `c` at `ids.compare` and whose `lean_is_scalar` at `ids.isScalar`
is the adapted external, at every runtime that includes the adapted `lean_is_scalar`, the Clight1
`dec` wrapper of `c` over the `lean_object *` of `headerIds` returns, on the scalar objects
`taggedWord m` and `taggedWord n` of two `Nat`s below `Source.Model.bound`, the `uint8_t` of
`c.test m n`, when its parameters differ. -/
theorem computes_natDec_small (c : NatComparison) (nat : c.domain = .nat)
    (compareTarget : CallTarget program (clight1DecFunction (objectPointer headerIds) ids)
      ids.compare (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids))
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    {m n : Nat} (fitsM : m < Source.Model.bound) (fitsN : n < Source.Model.bound) :
    Computes program runtime (clight1DecFunction (objectPointer headerIds) ids)
      [.long (taggedWord m), .long (taggedWord n)] (.int (if c.test m n then 1 else 0)) := by
  have word : c.fastPath = .word := by cases c <;> first | rfl | cases nat
  exact computes_dec_of_read c compareTarget isScalarTarget
    (fun int => nomatch word.symm.trans int) (fun int => nomatch word.symm.trans int) isScalar
    first_ne_second (fun int => nomatch word.symm.trans int) (ghost := ⟨fun _ _ => none⟩)
    (memory := Memory.empty)
    (by rw [nat]; simp only [Contract.NumberDomain.read, MpzGhost.natOf_taggedWord _ _ fitsM,
      Option.map_some])
    (by rw [nat]; simp only [Contract.NumberDomain.read, MpzGhost.natOf_taggedWord _ _ fitsN,
      Option.map_some])

/-- The `Bool` of the comparison `c` on two `Nat`s by the decision of `Nat` that it names
(`NatComparison.source`): `decide (m = n)` (`Nat.decEq`), `decide (m < n)` (`Nat.decLt`) and
`decide (m ≤ n)` (`Nat.decLe`) for the `Nat` comparisons, and `c.test` on the casts of `m` and `n`
to `Int` for the `Int` comparisons. -/
def natTest : NatComparison → Nat → Nat → Bool
  | .eq, m, n => decide (m = n)
  | .lt, m, n => decide (m < n)
  | .le, m, n => decide (m ≤ n)
  | c, m, n => c.test m n

/-- `natTest c m n` is `c.test` on the casts of `m` and `n` to `Int`. -/
theorem natTest_eq_test (c : NatComparison) (m n : Nat) : natTest c m n = c.test m n := by
  cases c <;> simp [natTest, NatComparison.test, Int.ofNat_inj]

/-- **`lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le` on two small `Nat`s, by the
decision of `Nat`.** `computes_natDec_small` with the result `natTest c m n`, the `Bool` of
`Nat.decEq`, `Nat.decLt` or `Nat.decLe` on `m` and `n` (`natTest_eq_test`), which is `decide` of
the relation of `Nat` on `m` and `n` by definition, also on arguments that are not numerals: the
row of the nodes of the `Nat` comparisons of the call route at the dispatcher
(`Tactic.Codegen.Calls.natDecDispatcherNodes`). -/
theorem computes_natTest_small (c : NatComparison) (nat : c.domain = .nat)
    (compareTarget : CallTarget program (clight1DecFunction (objectPointer headerIds) ids)
      ids.compare (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids))
    (isScalarTarget : ExternalTarget program
      (clight1CompareFunction c.fastPath c.operation (objectPointer headerIds) ids) ids.isScalar
      AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) (first_ne_second : ids.first ≠ ids.second)
    {m n : Nat} (fitsM : m < Source.Model.bound) (fitsN : n < Source.Model.bound) :
    Computes program runtime (clight1DecFunction (objectPointer headerIds) ids)
      [.long (taggedWord m), .long (taggedWord n)] (.int (if natTest c m n then 1 else 0)) := by
  rw [natTest_eq_test]
  exact computes_natDec_small c nat compareTarget isScalarTarget isScalar first_ne_second fitsM
    fitsN

end LeanCodegen.Tactic.Header.NatCompare
