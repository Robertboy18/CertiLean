/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Entry
import LeanCodegen.ToClight.Strings

/-!
# Lowering of literals

The exact lowering of literal values and of generated C string literals. `NamedExternal`
pins runtime externals to their emitted names. For natural literals,
`emittedNatLiteralClightExpr` and `emittedNatLiteralValue` give the Clight constant and
value that emission selects; `EmittedNatLiteralSupported`,
`NatLiteralTargetCompatibility` and `NatLiteralTargetSupport` fix the target domain (for
LP64, LLP64 and ILP32), and LP64 lemmas cover the in-range and fallback shapes.
`GeneratedNatLiteralCastLaws` and `CompCertLp64GeneratedNatCastLaws` supply the casts
generated calls need, leading to `evalEmittedNatLiteral` and `lowerEmittedNatLiteral`.
`boxedArgumentElementOffset` and `InitializedBoxedArgumentArray` describe the
initialized `_args` array of boxed entries.

`LiteralLowering` extends this to every integer suffix and to the five scalar literal
constructors (`IsScalarLiteral`, `lowerEmittedScalarLiteralValue`), and `Registration`
in `LiteralStringLowering` records the state transition by which
`ToClight.registerString` reuses or registers a string global.
-/

namespace LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/-- The selected Clight external has the exact emitted runtime name. -/
def NamedExternal
    (context : ToClight.Context)
    (name : String)
    (external : Clight.ExternalFunction) : Prop :=
  ∃ signature,
    external = ToClight.externalFunction context name signature

/--
The exact Clight constant determined by natural-literal emission
on a supported C target.
-/
def emittedNatLiteralClightExpr
    (context : ToClight.Context)
    (value : Nat) : Clight.Expr :=
  match
      Surface.integerLiteralType
        context.target.integers value .none with
  | some (.int signedness) =>
      .constInt (UInt32.ofNat value)
        (ToClight.intType signedness)
  | some (.long signedness) =>
      if context.target.integers.longBits = 64 then
        .constLong (UInt64.ofNat value)
          (.long (ToClight.ofSignedness signedness) Clight.noAttr)
      else
        .constInt (UInt32.ofNat value)
          (ToClight.intType signedness)
  | some (.longLong signedness) =>
      .constLong (UInt64.ofNat value)
        (.long (ToClight.ofSignedness signedness) Clight.noAttr)
  | _ =>
      .constInt 0 (ToClight.intType .signed)

/-- The semantic value of the exact generated Clight natural constant. -/
def emittedNatLiteralValue
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (value : Nat) : model.Value :=
  match emittedNatLiteralClightExpr context value with
  | .constInt bits _ =>
      model.intValue bits
  | .constLong bits _ =>
      model.longValue bits
  | _ =>
      model.undefined

/--
The natural literal has a C integer type on the selected target.

This is exactly the domain on which `Direct.natLiteral` can succeed. Keeping
the premise visible prevents semantic operator laws from making claims about
the fallback branch of `emittedNatLiteralClightExpr`, which is not generated
by a successful emitter execution.
-/
def EmittedNatLiteralSupported
    (context : ToClight.Context)
    (value : Nat) : Prop :=
  ∃ type,
    Surface.integerLiteralType
        context.target.integers value .none =
      some type

/-- The exact Clight result type of the emitted `lean_obj_tag` call. -/
def leanObjTagResultType : Clight.CType :=
  ToClight.intType .unsigned

/-- `ToClight.ofType` translates the Surface-C type `unsigned int` to `leanObjTagResultType` in every context. -/
@[simp] theorem ofType_unsignedInt
    (context : ToClight.Context) :
    ToClight.ofType context (.int .unsigned) =
      .ok leanObjTagResultType :=
  by
    simp only [ToClight.ofType]
    change
      Except.ok leanObjTagResultType =
        Except.ok leanObjTagResultType
    rfl

/--
The direct emitter and checked Clight lowerer use the same C target, whose
`long` and `long long` widths are representable by CompCert 3.18 Clight.
-/
structure NatLiteralTargetCompatibility
    (directContext : Direct.Context)
    (clightContext : ToClight.Context) : Prop where
  target_eq :
    directContext.target = clightContext.target
  long_supported :
    clightContext.target.integers.longBits = 32 ∨
      clightContext.target.integers.longBits = 64
  longLong_supported :
    clightContext.target.integers.longLongBits = 64

/--
The target-width part of natural-literal compatibility, independent of any
particular direct-emitter context.
-/
structure NatLiteralTargetSupport
    (target : Surface.TargetModel) : Prop where
  long_supported :
    target.integers.longBits = 32 ∨
      target.integers.longBits = 64
  longLong_supported :
    target.integers.longLongBits = 64

/-- Target support for natural literals on `clightContext.target`, together with
`directContext.target = clightContext.target`, gives `NatLiteralTargetCompatibility directContext clightContext`. -/
theorem NatLiteralTargetSupport.toCompatibility
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (support : NatLiteralTargetSupport clightContext.target)
    (targetEq :
      directContext.target = clightContext.target) :
    NatLiteralTargetCompatibility directContext clightContext where
  target_eq := targetEq
  long_supported := support.long_supported
  longLong_supported := support.longLong_supported

/-- The LP64 target supports natural literals. -/
theorem NatLiteralTargetSupport.lp64 :
    NatLiteralTargetSupport Surface.TargetModel.lp64 := by
  constructor <;>
    simp [Surface.TargetModel.lp64, Surface.IntegerModel.lp64]

/-- The LLP64 target supports natural literals. -/
theorem NatLiteralTargetSupport.llp64 :
    NatLiteralTargetSupport Surface.TargetModel.llp64 := by
  constructor <;>
    simp [Surface.TargetModel.llp64, Surface.IntegerModel.ilp32]

/-- The ILP32 target supports natural literals. -/
theorem NatLiteralTargetSupport.ilp32 :
    NatLiteralTargetSupport Surface.TargetModel.ilp32 := by
  constructor <;>
    simp [Surface.TargetModel.ilp32, Surface.IntegerModel.ilp32]

/--
A successful natural-literal emission supplies the exact domain
premise needed by the CompCert comparison law.
-/
theorem emittedNatLiteralSupported_of_emission
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (value : Nat)
    (expression : Surface.Expr)
    (emission :
      Direct.natLiteral directContext value = .ok expression) :
    EmittedNatLiteralSupported clightContext value := by
  unfold Direct.natLiteral Direct.integerLiteral at emission
  cases inferred :
      Surface.integerLiteralType
        directContext.target.integers value .none with
  | none =>
      simp [inferred] at emission
  | some type =>
      refine ⟨type, ?_⟩
      rw [← compatibility.target_eq]
      exact inferred

/--
Every successfully typed nonnegative decimal literal on LP64 fits the signed
64-bit range.
-/
theorem emittedNatLiteralSupported_lp64_lt
    (context : ToClight.Context)
    (value : Nat)
    (targetEq : context.target = Surface.TargetModel.lp64)
    (supported : EmittedNatLiteralSupported context value) :
    value < 2 ^ 63 := by
  rcases supported with ⟨type, inferred⟩
  by_cases fit : value < 2 ^ 63
  · exact fit
  · have fitLower : 2 ^ 63 ≤ value :=
      Nat.le_of_not_gt fit
    have notIntFit : ¬value < 2 ^ 31 := by
      omega
    rw [targetEq] at inferred
    simp [Surface.integerLiteralType, Surface.TargetModel.lp64,
      Surface.IntegerModel.lp64, Surface.fitsSignedDecimal,
      notIntFit, Nat.not_lt.mpr fitLower] at inferred

/--
The exact two Clight literal shapes selected by natural-literal
emission on LP64.
-/
theorem emittedNatLiteralClightExpr_lp64
    (context : ToClight.Context)
    (value : Nat)
    (targetEq : context.target = Surface.TargetModel.lp64)
    (fit : value < 2 ^ 63) :
    emittedNatLiteralClightExpr context value =
      if value < 2 ^ 31 then
        .constInt (UInt32.ofNat value)
          (ToClight.intType .signed)
      else
        .constLong (UInt64.ofNat value)
          (.long .signed Clight.noAttr) := by
  by_cases intFit : value < 2 ^ 31
  · simp [emittedNatLiteralClightExpr, targetEq,
      Surface.integerLiteralType, Surface.TargetModel.lp64,
      Surface.IntegerModel.lp64, Surface.fitsSignedDecimal,
      intFit]
  · simp [emittedNatLiteralClightExpr, targetEq,
      Surface.integerLiteralType, Surface.TargetModel.lp64,
      Surface.IntegerModel.lp64, Surface.fitsSignedDecimal,
      ToClight.ofSignedness, intFit, fit]

/--
The semantic value paired with the exact LP64 natural-literal shape.
-/
theorem emittedNatLiteralValue_lp64
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (value : Nat)
    (targetEq : context.target = Surface.TargetModel.lp64)
    (fit : value < 2 ^ 63) :
    emittedNatLiteralValue model context value =
      if value < 2 ^ 31 then
        model.intValue (UInt32.ofNat value)
      else
        model.longValue (UInt64.ofNat value) := by
  have shape :=
    emittedNatLiteralClightExpr_lp64 context value targetEq fit
  by_cases intFit : value < 2 ^ 31
  · simp [emittedNatLiteralValue, shape, intFit]
  · simp [emittedNatLiteralValue, shape, intFit]

/--
An LP64 natural value outside the signed 64-bit decimal range takes the
defensive signed-zero fallback branch. Successful emission never
selects this branch, but total cast interfaces quantify over every `Nat`.
-/
theorem emittedNatLiteralClightExpr_lp64_overflow
    (context : ToClight.Context)
    (value : Nat)
    (targetEq : context.target = Surface.TargetModel.lp64)
    (overflow : ¬value < 2 ^ 63) :
    emittedNatLiteralClightExpr context value =
      .constInt 0 (ToClight.intType .signed) := by
  have intOverflow : ¬value < 2 ^ 31 := fun intFit =>
    overflow
      (Nat.lt_of_lt_of_le intFit (Nat.pow_le_pow_right (by decide) (by decide)))
  have intWidth : (0 : Nat) < 32 := by decide
  have longWidth : (0 : Nat) < 64 := by decide
  have noType :
      Surface.integerLiteralType context.target.integers value .none = none := by
    rewrite [targetEq]
    simp only [Surface.integerLiteralType, Surface.TargetModel.lp64,
      Surface.IntegerModel.lp64, Surface.fitsSignedDecimal,
      show (32 : Nat) - 1 = 31 from rfl, show (64 : Nat) - 1 = 63 from rfl,
      intWidth, longWidth, intOverflow, overflow, decide_true, decide_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  unfold emittedNatLiteralClightExpr
  rewrite [noType]
  rfl

/-- The semantic value paired with the LP64 signed-zero fallback branch. -/
theorem emittedNatLiteralValue_lp64_overflow
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (value : Nat)
    (targetEq : context.target = Surface.TargetModel.lp64)
    (overflow : ¬value < 2 ^ 63) :
    emittedNatLiteralValue model context value =
      model.intValue 0 := by
  rw [emittedNatLiteralValue]
  simp [emittedNatLiteralClightExpr_lp64_overflow context value
    targetEq overflow]

/--
Successful C conversions required by all generated natural-literal call
arguments. This derived interface follows the emitter's exact literal
selection and hides the signed-`int` versus signed-`long` split.
-/
structure GeneratedNatLiteralCastLaws
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop where
  size :
    ∀ value memory,
      ∃ converted,
        model.cast
            (emittedNatLiteralValue model clightContext value)
            (emittedNatLiteralClightExpr clightContext value).typeOf
            (ScalarClight.sizeType clightContext)
            memory =
          some converted
  uint32 :
    ∀ value memory,
      ∃ converted,
        model.cast
            (emittedNatLiteralValue model clightContext value)
            (emittedNatLiteralClightExpr clightContext value).typeOf
            ScalarClight.uint32Type
            memory =
          some converted
  uint8 :
    ∀ value memory,
      ∃ converted,
        model.cast
            (emittedNatLiteralValue model clightContext value)
            (emittedNatLiteralClightExpr clightContext value).typeOf
            ScalarClight.uint8Type
            memory =
          some converted

/--
The six elementary LP64 `sem_cast` facts exposed directly by CompCert 3.18.
Every emitted natural constant is either a signed `int`, a signed `long`, or
the signed-zero fallback, so these equations imply
`GeneratedNatLiteralCastLaws`.
-/
structure CompCertLp64GeneratedNatCastLaws
    (model : ClightSemantics.Model) : Prop where
  intToUInt8 :
    ∀ bits memory,
      ∃ converted,
        model.cast
            (model.intValue bits)
            (ToClight.intType .signed)
            ScalarClight.uint8Type
            memory =
          some converted
  longToUInt8 :
    ∀ bits memory,
      ∃ converted,
        model.cast
            (model.longValue bits)
            (.long .signed Clight.noAttr)
            ScalarClight.uint8Type
            memory =
          some converted
  intToUInt32 :
    ∀ bits memory,
      ∃ converted,
        model.cast
            (model.intValue bits)
            (ToClight.intType .signed)
            ScalarClight.uint32Type
            memory =
          some converted
  longToUInt32 :
    ∀ bits memory,
      ∃ converted,
        model.cast
            (model.longValue bits)
            (.long .signed Clight.noAttr)
            ScalarClight.uint32Type
            memory =
          some converted
  intToUInt64 :
    ∀ bits memory,
      ∃ converted,
        model.cast
            (model.intValue bits)
            (ToClight.intType .signed)
            ScalarClight.uint64Type
            memory =
          some converted
  longToUInt64 :
    ∀ bits memory,
      ∃ converted,
        model.cast
            (model.longValue bits)
            (.long .signed Clight.noAttr)
            ScalarClight.uint64Type
            memory =
          some converted

namespace CompCertLp64GeneratedNatCastLaws

/--
The two elementary cast equations cover the exact signed-`int`, signed-`long`,
and fallback shapes selected by LP64 natural-literal emission.
-/
theorem emittedCastAvailable
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (targetEq : clightContext.target = Surface.TargetModel.lp64)
    {targetType : Clight.CType}
    (intCast :
      ∀ bits memory,
        ∃ converted,
          model.cast
              (model.intValue bits)
              (ToClight.intType .signed)
              targetType memory =
            some converted)
    (longCast :
      ∀ bits memory,
        ∃ converted,
          model.cast
              (model.longValue bits)
              (.long .signed Clight.noAttr)
              targetType memory =
            some converted)
    (value : Nat)
    (memory : model.Memory) :
    ∃ converted,
      model.cast
          (emittedNatLiteralValue model clightContext value)
          (emittedNatLiteralClightExpr clightContext value).typeOf
          targetType memory =
        some converted := by
  by_cases fit : value < 2 ^ 63
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64 clightContext value targetEq fit
    have valueShape :=
      emittedNatLiteralValue_lp64 model clightContext value targetEq fit
    by_cases intFit : value < 2 ^ 31
    · simpa [expressionShape, valueShape, intFit, Clight.Expr.typeOf] using
        intCast (UInt32.ofNat value) memory
    · simpa [expressionShape, valueShape, intFit, Clight.Expr.typeOf] using
        longCast (UInt64.ofNat value) memory
  · have expressionShape :=
      emittedNatLiteralClightExpr_lp64_overflow clightContext value
        targetEq fit
    have valueShape :=
      emittedNatLiteralValue_lp64_overflow model clightContext value
        targetEq fit
    simpa [expressionShape, valueShape, Clight.Expr.typeOf] using
      intCast 0 memory

/-- Assemble the six raw CompCert cast equations into the emitter interface. -/
theorem toGeneratedNatLiteralCastLaws
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (laws : CompCertLp64GeneratedNatCastLaws model)
    (targetEq : clightContext.target = Surface.TargetModel.lp64) :
    GeneratedNatLiteralCastLaws model clightContext where
  size := by
    intro value memory
    simpa [ScalarClight.sizeType, ScalarClight.uint64Type, targetEq,
      Surface.TargetModel.lp64] using
      emittedCastAvailable targetEq laws.intToUInt64 laws.longToUInt64
        value memory
  uint32 := by
    intro value memory
    exact
      emittedCastAvailable targetEq laws.intToUInt32 laws.longToUInt32
        value memory
  uint8 := by
    intro value memory
    exact
      emittedCastAvailable targetEq laws.intToUInt8 laws.longToUInt8
        value memory

end CompCertLp64GeneratedNatCastLaws

/-- Clight evaluation of a natural constant. -/
theorem evalEmittedNatLiteral
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : Nat) :
    ClightSemantics.EvalExpr model locals temps memory
      (emittedNatLiteralClightExpr context value)
      (emittedNatLiteralValue model context value) := by
  cases inferred :
      Surface.integerLiteralType
        context.target.integers value .none with
  | none =>
      simpa [emittedNatLiteralValue,
        emittedNatLiteralClightExpr, inferred] using
        (ClightSemantics.EvalExpr.constInt
          (model := model) (locals := locals) (temps := temps)
          (memory := memory) (bits := 0)
          (type := ToClight.intType .signed))
  | some type =>
      cases type with
      | int signedness =>
          simpa [emittedNatLiteralValue,
            emittedNatLiteralClightExpr, inferred] using
            (ClightSemantics.EvalExpr.constInt
              (model := model) (locals := locals) (temps := temps)
              (memory := memory) (bits := UInt32.ofNat value)
              (type := ToClight.intType signedness))
      | long signedness =>
          by_cases hlong :
              context.target.integers.longBits = 64
          · simpa [emittedNatLiteralValue,
              emittedNatLiteralClightExpr, inferred, hlong] using
              (ClightSemantics.EvalExpr.constLong
                (model := model) (locals := locals) (temps := temps)
                (memory := memory) (bits := UInt64.ofNat value)
                (type :=
                  .long (ToClight.ofSignedness signedness)
                    Clight.noAttr))
          · simpa [emittedNatLiteralValue,
              emittedNatLiteralClightExpr, inferred, hlong] using
              (ClightSemantics.EvalExpr.constInt
                (model := model) (locals := locals) (temps := temps)
                (memory := memory) (bits := UInt32.ofNat value)
                (type := ToClight.intType signedness))
      | longLong signedness =>
          simpa [emittedNatLiteralValue,
            emittedNatLiteralClightExpr, inferred] using
            (ClightSemantics.EvalExpr.constLong
              (model := model) (locals := locals) (temps := temps)
              (memory := memory) (bits := UInt64.ofNat value)
              (type :=
                .long (ToClight.ofSignedness signedness)
                  Clight.noAttr))
      | void | bool | char | uint8 | uint16 | uint32 | uint64 | size |
          float32 | float64 | leanObject | named | pointer | array |
          function | unprototypedFunction =>
          simpa [emittedNatLiteralValue,
            emittedNatLiteralClightExpr, inferred] using
            (ClightSemantics.EvalExpr.constInt
              (model := model) (locals := locals) (temps := temps)
              (memory := memory) (bits := 0)
              (type := ToClight.intType .signed))

/--
Successful emission fixes both the Surface-C literal and its exact
checked Clight lowering. No lowering result is supplied independently.
-/
theorem lowerEmittedNatLiteral
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (value : Nat)
    (surfaceLiteral : Surface.Expr)
    (state : ToClight.State)
    (emission :
      Direct.natLiteral directContext value =
        .ok surfaceLiteral) :
    (ToClight.lowerExpr clightContext surfaceLiteral).run state =
      .ok
        ({ setup := []
           value :=
             emittedNatLiteralClightExpr clightContext value },
          state) := by
  unfold Direct.natLiteral Direct.integerLiteral at emission
  cases inferred :
      Surface.integerLiteralType
        directContext.target.integers value .none with
  | none =>
      simp [inferred] at emission
  | some type =>
      simp [inferred] at emission
      change
        Except.ok (.integer value .none type) =
          Except.ok surfaceLiteral at emission
      cases emission
      have typeShape :
          type = .int .signed ∨
            type = .long .signed ∨
              type = .longLong .signed := by
        simp only [Surface.integerLiteralType] at inferred
        split at inferred
        · simp_all
        · split at inferred
          · simp_all
          · split at inferred
            · simp_all
            · simp_all
      rw [compatibility.target_eq] at inferred
      rcases typeShape with rfl | rfl | rfl
      · simp [ToClight.lowerExpr, ToClight.integerExpr,
          ToClight.integerExprResult, inferred,
          ToClight.ofType, emittedNatLiteralClightExpr,
          Bind.bind, Pure.pure, StateT.bind, StateT.lift,
          StateT.pure, StateT.run,
          Except.bind, Except.pure]
      · rcases compatibility.long_supported with hlong | hlong
        · simp [ToClight.lowerExpr, ToClight.integerExpr,
            ToClight.integerExprResult, inferred,
            ToClight.ofType, emittedNatLiteralClightExpr, hlong,
            Bind.bind, Pure.pure, StateT.bind, StateT.lift,
            StateT.pure, StateT.run,
            Except.bind, Except.pure]
        · simp [ToClight.lowerExpr, ToClight.integerExpr,
            ToClight.integerExprResult, inferred,
            ToClight.ofType, emittedNatLiteralClightExpr, hlong,
            Bind.bind, Pure.pure, StateT.bind, StateT.lift,
            StateT.pure, StateT.run,
            Except.bind, Except.pure]
      · simp [ToClight.lowerExpr, ToClight.integerExpr,
          ToClight.integerExprResult, inferred,
          ToClight.ofType, emittedNatLiteralClightExpr,
          compatibility.longLong_supported, Bind.bind, Pure.pure,
          StateT.bind, StateT.lift, StateT.pure, StateT.run,
          Except.bind, Except.pure]

/--
The checked integer expression recovered from a successful natural
literal is the same Clight constant used by its semantic evaluation theorem.
-/
theorem loweredEmittedNatLiteral_eq
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {value : Nat}
    {literalType : Surface.CType}
    {indexExpression : Clight.Expr}
    (state : ToClight.State)
    (emission :
      Direct.natLiteral directContext value =
        .ok (.integer value .none literalType))
    (lowering :
      ToClight.integerExprResult clightContext value .none literalType =
        .ok indexExpression) :
    indexExpression =
      emittedNatLiteralClightExpr clightContext value := by
  have actualLowering :
      (ToClight.lowerExpr clightContext
        (.integer value .none literalType)).run state =
        .ok
          ({ setup := []
             value := indexExpression },
            state) := by
    simp only [ToClight.lowerExpr, ToClight.integerExpr]
    rw [lowering]
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure]
    rfl
  have emittedLowering :=
    lowerEmittedNatLiteral directContext clightContext compatibility
      value (.integer value .none literalType) state emission
  have resultEquality :=
    Except.ok.inj (actualLowering.symm.trans emittedLowering)
  exact congrArg (fun result => result.1.value) resultEquality

/--
A successfully emitted and lowered boxed declaration supplies the integer
domain premise required by CompCert pointer addition.
-/
theorem boxedArgumentEntry_natLiteralSupported
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    {entry : Lean.Compiler.LCNF.Param .impure × Nat}
    {surfaceStatement : Surface.Statement}
    {initialState finalState : ToClight.State}
    {clightStatement : Clight.Statement}
    (lowering :
      SemanticBridge.BoxedArgumentEntryLowering directContext clightContext
        entry surfaceStatement initialState finalState clightStatement) :
    EmittedNatLiteralSupported clightContext entry.2 := by
  obtain
    ⟨_parameter, _index, _literalType, _clightLeft, _clightRight,
      _entryEq, _surfaceEq, emission, _statementLowering, _statementEq⟩ :=
    lowering
  obtain
    ⟨_emittedParameter, emittedIndex, emittedLiteralType,
      emittedEntryEq, literalEmission, _emittedSurfaceEq, _noSetup⟩ :=
    SemanticBridge.emitBoxedArgumentEntry_noSetup clightContext emission
  have supported :=
    emittedNatLiteralSupported_of_emission compatibility emittedIndex
      (.integer emittedIndex .none emittedLiteralType) literalEmission
  have indexEq :
      entry.2 = emittedIndex :=
    congrArg Prod.snd emittedEntryEq
  simpa [indexEq] using supported

/--
The exact offset reached by CompCert pointer addition for `_args[index]`.
`offsetOfInt` and `addOffset` correspond to `Ptrofs.repr` and `Ptrofs.add`.
-/
def boxedArgumentElementOffset
    (model : ClightSemantics.Model)
    (elementType : Clight.CType)
    (arrayOffset : model.Offset)
    (index : Nat) : model.Offset :=
  model.addOffset arrayOffset
    (model.offsetOfInt (model.sizeOf elementType * Int.ofNat index))

/--
The incoming boxed-argument array is initialized with one canonical Lean object
pointer at each of its first `count` subscripts, `_args[0]` to
`_args[count - 1]` (the generated unpack prefix reads `_args[i]` only for the
parameter indices `i < declaration.params.size`).

The value map exposes the pointed-to CompCert block and offset separately. This
keeps the invariant strong enough to obtain the exact same-type cast used by a
generated Clight assignment from `PointerMemoryLaws`.
-/
def InitializedBoxedArgumentArray
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (count : Nat)
    (arrayBlock : model.Block)
    (arrayOffset : model.Offset)
    (values : Nat → model.Block × model.Offset)
    (memory : model.Memory) : Prop :=
  ∀ index, index < count →
    model.dereference
      (ToClight.pointerType clightContext.leanObjectType)
      memory arrayBlock
      (boxedArgumentElementOffset model
        (ToClight.pointerType clightContext.leanObjectType)
        arrayOffset index)
      model.fullBitfield
      (model.pointerValue (values index).1 (values index).2)

/--
A generated pointer store to a block distinct from the argument array preserves
the complete initialized-array invariant.
-/
theorem InitializedBoxedArgumentArray.preservedByPointerAssignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {count : Nat}
    (pointerMemoryLaws :
      ClightSemantics.PointerMemoryLaws model)
    {arrayBlock destinationBlock : model.Block}
    {arrayOffset destinationOffset : model.Offset}
    {values : Nat → model.Block × model.Offset}
    {memory memory' : model.Memory}
    {assignedValue : model.Value}
    (initialized :
      InitializedBoxedArgumentArray model clightContext count
        arrayBlock arrayOffset values memory)
    (blocksDistinct :
      destinationBlock ≠ arrayBlock)
    (assignment :
      model.assign
        (ToClight.pointerType clightContext.leanObjectType)
        memory destinationBlock destinationOffset model.fullBitfield
        assignedValue memory') :
    InitializedBoxedArgumentArray model clightContext count
      arrayBlock arrayOffset values memory' := by
  intro index bounded
  simpa [ToClight.pointerType] using
    pointerMemoryLaws.pointerAssignmentPreservesOtherPointer
      blocksDistinct assignment (initialized index bounded)

universe u

end LeanCodegen.EmitC.RuntimeRefinement

/-!
### Lowering of literal values

This module isolates the deterministic compiler boundary for LCNF literals.
It first generalizes the existing natural-literal certificate to every integer
suffix used by the emitter, then derives the exact checked Clight
expression for all five scalar literal constructors.

The operational assignment proof is deliberately separate: this file only
states what the emitter and checked lowerer produce.
-/

namespace LeanCodegen.EmitC.LiteralLowering

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC
open RuntimeRefinement

/--
Literal lowering needs the integer-width agreement used elsewhere and a
supported pointer width for the emitted `size_t` cast.
-/
structure TargetCompatibility
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    extends NatLiteralTargetCompatibility directContext clightContext where
  pointer_supported :
    clightContext.target.pointerBits = 32 ∨
      clightContext.target.pointerBits = 64

/--
The exact Clight constant selected for one successfully emitted C integer
token. The fallback is unreachable under `Direct.integerLiteral` success.
-/
def emittedIntegerLiteralClightExpr
    (context : ToClight.Context)
    (value : Nat)
    (suffix : Surface.IntegerSuffix) : Clight.Expr :=
  match
      Surface.integerLiteralType
        context.target.integers value suffix with
  | some (.int signedness) =>
      .constInt (UInt32.ofNat value)
        (ToClight.intType signedness)
  | some (.long signedness) =>
      if context.target.integers.longBits = 64 then
        .constLong (UInt64.ofNat value)
          (.long (ToClight.ofSignedness signedness) Clight.noAttr)
      else
        .constInt (UInt32.ofNat value)
          (ToClight.intType signedness)
  | some (.longLong signedness) =>
      .constLong (UInt64.ofNat value)
        (.long (ToClight.ofSignedness signedness) Clight.noAttr)
  | _ =>
      .constInt 0 (ToClight.intType .signed)

/-- The semantic value of the exact emitted integer constant. -/
def emittedIntegerLiteralValue
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (value : Nat)
    (suffix : Surface.IntegerSuffix) : model.Value :=
  match emittedIntegerLiteralClightExpr context value suffix with
  | .constInt bits _ =>
      model.intValue bits
  | .constLong bits _ =>
      model.longValue bits
  | _ =>
      model.undefined

/-- Clight evaluation of an integer token. -/
theorem evalEmittedIntegerLiteral
    (model : ClightSemantics.Model)
    (context : ToClight.Context)
    (locals : ClightSemantics.LocalEnvironment model)
    (temps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (value : Nat)
    (suffix : Surface.IntegerSuffix) :
    ClightSemantics.EvalExpr model locals temps memory
      (emittedIntegerLiteralClightExpr context value suffix)
      (emittedIntegerLiteralValue model context value suffix) := by
  cases inferred :
      Surface.integerLiteralType
        context.target.integers value suffix with
  | none =>
      simpa [emittedIntegerLiteralValue,
        emittedIntegerLiteralClightExpr, inferred] using
        (ClightSemantics.EvalExpr.constInt
          (model := model) (locals := locals) (temps := temps)
          (memory := memory) (bits := 0)
          (type := ToClight.intType .signed))
  | some type =>
      cases type with
      | int signedness =>
          simpa [emittedIntegerLiteralValue,
            emittedIntegerLiteralClightExpr, inferred] using
            (ClightSemantics.EvalExpr.constInt
              (model := model) (locals := locals) (temps := temps)
              (memory := memory) (bits := UInt32.ofNat value)
              (type := ToClight.intType signedness))
      | long signedness =>
          by_cases hlong :
              context.target.integers.longBits = 64
          · simpa [emittedIntegerLiteralValue,
              emittedIntegerLiteralClightExpr, inferred, hlong] using
              (ClightSemantics.EvalExpr.constLong
                (model := model) (locals := locals) (temps := temps)
                (memory := memory) (bits := UInt64.ofNat value)
                (type :=
                  .long (ToClight.ofSignedness signedness)
                    Clight.noAttr))
          · simpa [emittedIntegerLiteralValue,
              emittedIntegerLiteralClightExpr, inferred, hlong] using
              (ClightSemantics.EvalExpr.constInt
                (model := model) (locals := locals) (temps := temps)
                (memory := memory) (bits := UInt32.ofNat value)
                (type := ToClight.intType signedness))
      | longLong signedness =>
          simpa [emittedIntegerLiteralValue,
            emittedIntegerLiteralClightExpr, inferred] using
            (ClightSemantics.EvalExpr.constLong
              (model := model) (locals := locals) (temps := temps)
              (memory := memory) (bits := UInt64.ofNat value)
              (type :=
                .long (ToClight.ofSignedness signedness)
                  Clight.noAttr))
      | void | bool | char | uint8 | uint16 | uint32 | uint64 | size |
          float32 | float64 | leanObject | named | pointer | array |
          function | unprototypedFunction =>
          simpa [emittedIntegerLiteralValue,
            emittedIntegerLiteralClightExpr, inferred] using
            (ClightSemantics.EvalExpr.constInt
              (model := model) (locals := locals) (temps := temps)
              (memory := memory) (bits := 0)
              (type := ToClight.intType .signed))

/-- Every successful C integer-token inference has one of its six legal types. -/
theorem integerLiteralType_shape
    {model : Surface.IntegerModel}
    {value : Nat}
    {suffix : Surface.IntegerSuffix}
    {type : Surface.CType}
    (inferred :
      Surface.integerLiteralType model value suffix = some type) :
    type = .int .signed ∨
      type = .int .unsigned ∨
        type = .long .signed ∨
          type = .long .unsigned ∨
            type = .longLong .signed ∨
              type = .longLong .unsigned := by
  cases suffix with
  | none =>
      simp only [Surface.integerLiteralType] at inferred
      split at inferred
      · injection inferred with type_eq
        subst type
        exact .inl rfl
      · split at inferred
        · injection inferred with type_eq
          subst type
          exact .inr (.inr (.inl rfl))
        · split at inferred
          · injection inferred with type_eq
            subst type
            exact .inr (.inr (.inr (.inr (.inl rfl))))
          · cases inferred
  | unsigned =>
      simp only [Surface.integerLiteralType] at inferred
      split at inferred
      · injection inferred with type_eq
        subst type
        exact .inr (.inl rfl)
      · split at inferred
        · injection inferred with type_eq
          subst type
          exact .inr (.inr (.inr (.inl rfl)))
        · split at inferred
          · injection inferred with type_eq
            subst type
            exact .inr (.inr (.inr (.inr (.inr rfl))))
          · cases inferred
  | unsignedLongLong =>
      simp only [Surface.integerLiteralType] at inferred
      split at inferred
      · injection inferred with type_eq
        subst type
        exact .inr (.inr (.inr (.inr (.inr rfl))))
      · cases inferred

/--
Successful emission fixes the exact checked Clight constant for
every supported integer suffix.
-/
theorem lowerEmittedIntegerLiteral
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      NatLiteralTargetCompatibility directContext clightContext)
    (value : Nat)
    (suffix : Surface.IntegerSuffix)
    (surfaceLiteral : Surface.Expr)
    (state : ToClight.State)
    (emission :
      Direct.integerLiteral directContext value suffix =
        .ok surfaceLiteral) :
    (ToClight.lowerExpr clightContext surfaceLiteral).run state =
      .ok
        ({ setup := []
           value :=
             emittedIntegerLiteralClightExpr
               clightContext value suffix },
          state) := by
  unfold Direct.integerLiteral at emission
  cases inferred :
      Surface.integerLiteralType
        directContext.target.integers value suffix with
  | none =>
      simp [inferred] at emission
  | some type =>
      simp [inferred] at emission
      change
        Except.ok (.integer value suffix type) =
          Except.ok surfaceLiteral at emission
      cases emission
      have typeShape :
          type = .int .signed ∨
            type = .int .unsigned ∨
              type = .long .signed ∨
                type = .long .unsigned ∨
                  type = .longLong .signed ∨
                    type = .longLong .unsigned := by
        exact integerLiteralType_shape inferred
      rw [compatibility.target_eq] at inferred
      rcases typeShape with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ToClight.lowerExpr, ToClight.integerExpr,
          ToClight.integerExprResult, inferred,
          ToClight.ofType, emittedIntegerLiteralClightExpr,
          Bind.bind, Pure.pure, StateT.bind, StateT.lift,
          StateT.pure, StateT.run, Except.bind, Except.pure]
      · simp [ToClight.lowerExpr, ToClight.integerExpr,
          ToClight.integerExprResult, inferred,
          emittedIntegerLiteralClightExpr,
          leanObjTagResultType,
          Bind.bind, Pure.pure, StateT.bind, StateT.lift,
          StateT.pure, StateT.run, Except.bind, Except.pure]
      · rcases compatibility.long_supported with hlong | hlong
        · simp [ToClight.lowerExpr, ToClight.integerExpr,
            ToClight.integerExprResult, inferred,
            ToClight.ofType, emittedIntegerLiteralClightExpr, hlong,
            Bind.bind, Pure.pure, StateT.bind, StateT.lift,
            StateT.pure, StateT.run, Except.bind, Except.pure]
        · simp [ToClight.lowerExpr, ToClight.integerExpr,
            ToClight.integerExprResult, inferred,
            ToClight.ofType, emittedIntegerLiteralClightExpr, hlong,
            Bind.bind, Pure.pure, StateT.bind, StateT.lift,
            StateT.pure, StateT.run, Except.bind, Except.pure]
      · rcases compatibility.long_supported with hlong | hlong
        · simp [ToClight.lowerExpr, ToClight.integerExpr,
            ToClight.integerExprResult, inferred,
            ToClight.ofType, emittedIntegerLiteralClightExpr, hlong,
            Bind.bind, Pure.pure, StateT.bind, StateT.lift,
            StateT.pure, StateT.run, Except.bind, Except.pure]
        · simp [ToClight.lowerExpr, ToClight.integerExpr,
            ToClight.integerExprResult, inferred,
            ToClight.ofType, emittedIntegerLiteralClightExpr, hlong,
            Bind.bind, Pure.pure, StateT.bind, StateT.lift,
            StateT.pure, StateT.run, Except.bind, Except.pure]
      · simp [ToClight.lowerExpr, ToClight.integerExpr,
          ToClight.integerExprResult, inferred,
          ToClight.ofType, emittedIntegerLiteralClightExpr,
          compatibility.longLong_supported, Bind.bind, Pure.pure,
          StateT.bind, StateT.lift, StateT.pure, StateT.run,
          Except.bind, Except.pure]
      · simp [ToClight.lowerExpr, ToClight.integerExpr,
          ToClight.integerExprResult, inferred,
          ToClight.ofType, emittedIntegerLiteralClightExpr,
          compatibility.longLong_supported, Bind.bind, Pure.pure,
          StateT.bind, StateT.lift, StateT.pure, StateT.run,
          Except.bind, Except.pure]

/-- The scalar literal constructors handled without a runtime call. -/
inductive IsScalarLiteral : LitValue → Prop where
  | uint8 (value : UInt8) :
      IsScalarLiteral (.uint8 value)
  | uint16 (value : UInt16) :
      IsScalarLiteral (.uint16 value)
  | uint32 (value : UInt32) :
      IsScalarLiteral (.uint32 value)
  | uint64 (value : UInt64) :
      IsScalarLiteral (.uint64 value)
  | usize (value : UInt64) :
      IsScalarLiteral (.usize value)

/-- Checked Clight expression emitted for a scalar LCNF literal. -/
def scalarLiteralClightExpr
    (context : ToClight.Context) : LitValue → Clight.Expr
  | .uint8 value =>
      emittedIntegerLiteralClightExpr context value.toNat .none
  | .uint16 value =>
      emittedIntegerLiteralClightExpr context value.toNat .none
  | .uint32 value =>
      emittedIntegerLiteralClightExpr context value.toNat .none
  | .uint64 value =>
      emittedIntegerLiteralClightExpr
        context value.toNat .unsignedLongLong
  | .usize value =>
      .cast
        (emittedIntegerLiteralClightExpr
          context value.toNat .unsignedLongLong)
        (ScalarClight.sizeType context)
  | .nat _ | .str _ =>
      .constInt 0 (ToClight.intType .signed)

/--
Every successfully emitted scalar literal lowers to its exact target-dependent
Clight expression and leaves lowering state unchanged.
-/
theorem lowerEmittedScalarLiteralValue
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (compatibility :
      TargetCompatibility directContext clightContext)
    {literal : LitValue}
    (scalar : IsScalarLiteral literal)
    (surfaceValue : Surface.Expr)
    (state : ToClight.State)
    (emission :
      Direct.emitLiteralValue directContext literal =
        .ok surfaceValue) :
    (ToClight.lowerExpr clightContext surfaceValue).run state =
      .ok
        ({ setup := []
           value := scalarLiteralClightExpr clightContext literal },
          state) := by
  cases scalar with
  | uint8 value =>
      simpa [Direct.emitLiteralValue, scalarLiteralClightExpr] using
        lowerEmittedIntegerLiteral directContext clightContext
          compatibility.toNatLiteralTargetCompatibility value.toNat .none
          surfaceValue state emission
  | uint16 value =>
      simpa [Direct.emitLiteralValue, scalarLiteralClightExpr] using
        lowerEmittedIntegerLiteral directContext clightContext
          compatibility.toNatLiteralTargetCompatibility value.toNat .none
          surfaceValue state emission
  | uint32 value =>
      simpa [Direct.emitLiteralValue, scalarLiteralClightExpr] using
        lowerEmittedIntegerLiteral directContext clightContext
          compatibility.toNatLiteralTargetCompatibility value.toNat .none
          surfaceValue state emission
  | uint64 value =>
      simpa [Direct.emitLiteralValue, scalarLiteralClightExpr] using
        lowerEmittedIntegerLiteral directContext clightContext
          compatibility.toNatLiteralTargetCompatibility value.toNat
          .unsignedLongLong surfaceValue state emission
  | usize value =>
      cases integerEmission :
          Direct.integerLiteral directContext value.toNat
            .unsignedLongLong with
      | error error =>
          simp only [Direct.emitLiteralValue, integerEmission,
            Bind.bind, Except.bind] at emission
          cases emission
      | ok integer =>
          simp only [Direct.emitLiteralValue, integerEmission,
            Bind.bind, Pure.pure, Except.bind, Except.pure] at emission
          injection emission with surfaceValue_eq
          subst surfaceValue
          have integerLowering :=
            lowerEmittedIntegerLiteral directContext clightContext
              compatibility.toNatLiteralTargetCompatibility value.toNat
              .unsignedLongLong integer state integerEmission
          simp only [ToClight.lowerExpr]
          rw [StateT.run_bind, integerLowering]
          rcases compatibility.pointer_supported with width | width
          · simp [scalarLiteralClightExpr, ScalarClight.sizeType,
              ToClight.ofType, ToClight.sizeType, width,
              Bind.bind, Pure.pure, StateT.bind, StateT.lift,
              StateT.pure, StateT.run, Except.bind, Except.pure,
              liftM, MonadLiftT.monadLift, MonadLift.monadLift]
          · simp [scalarLiteralClightExpr, ScalarClight.sizeType,
              ToClight.ofType, ToClight.sizeType, width,
              Bind.bind, Pure.pure, StateT.bind, StateT.lift,
              StateT.pure, StateT.run, Except.bind, Except.pure,
              liftM, MonadLiftT.monadLift, MonadLift.monadLift]

end LeanCodegen.EmitC.LiteralLowering

/-!
### Checked lowering of generated C string literals

Natural and string literals pass immutable byte strings to the
Lean runtime. This module isolates the stateful part of their checked Clight
lowering: selecting an existing string global or registering a new one.

The certificate is indexed by the actual input state and records the exact
identifier and output state chosen by `ToClight.registerString`. It therefore
does not assume a separate global identifier supply.
-/

namespace LeanCodegen.EmitC.LiteralStringLowering

open LeanCodegen.CompCert.V318

/-- The exact Clight address expression denoted by one generated C string. -/
def clightExpr
    (context : ToClight.Context)
    (value : String)
    (identifier : Clight.Ident) : Clight.Expr :=
  .addressOf
    (.variable identifier (ToClight.stringArrayType context value))
    (ToClight.stringPointerType context)

/--
The successful state transition selected by the string-global
registry for one literal occurrence.
-/
structure Registration
    (context : ToClight.Context)
    (initialState : ToClight.State)
    (value : String) : Type where
  identifier : Clight.Ident
  finalState : ToClight.State
  registration :
    (ToClight.registerString context value).run initialState =
      .ok (identifier, finalState)

namespace Registration

/-- A registered string lowers to its exact setup-free Clight address. -/
theorem lowerExpression
    {context : ToClight.Context}
    {initialState : ToClight.State}
    {value : String}
    (certificate : Registration context initialState value) :
    (ToClight.lowerExpr context
      (.string value context.target.charSignedness)).run initialState =
      .ok
        ({ setup := []
           value := clightExpr context value certificate.identifier },
          certificate.finalState) := by
  simp [ToClight.lowerExpr, clightExpr]
  rw [certificate.registration]
  rfl

/--
Invert successful lowering of the exact generated string expression without
guessing which string-table branch was taken.
-/
theorem ofLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {value : String}
    {loweredExpression : ToClight.LoweredExpr}
    (lowering :
      (ToClight.lowerExpr context
        (.string value context.target.charSignedness)).run initialState =
        .ok (loweredExpression, finalState)) :
    ∃ certificate : Registration context initialState value,
      certificate.finalState = finalState ∧
        loweredExpression =
          { setup := []
            value := clightExpr context value certificate.identifier } := by
  simp [ToClight.lowerExpr] at lowering
  cases registration :
      (ToClight.registerString context value).run initialState with
  | error error =>
      rw [registration] at lowering
      simp only [Functor.map, Except.map] at lowering
      cases lowering
  | ok result =>
      obtain ⟨identifier, registeredState⟩ := result
      rw [registration] at lowering
      simp only [Functor.map, Except.map] at lowering
      injection lowering with output_eq
      exact
        ⟨{
          identifier := identifier
          finalState := registeredState
          registration := registration
        },
        congrArg Prod.snd output_eq,
        (congrArg Prod.fst output_eq).symm⟩

/-- String registration preserves the accumulated automatic-variable list. -/
theorem finalVariables
    {context : ToClight.Context}
    {initialState : ToClight.State}
    {value : String}
    (certificate : Registration context initialState value) :
    certificate.finalState.variables = initialState.variables :=
  ToClight.registerString_preservesVariables context value
    initialState certificate.identifier certificate.finalState
    certificate.registration

/-- The selected atom remains paired with this exact byte string. -/
theorem finalEntryMember
    {context : ToClight.Context}
    {initialState : ToClight.State}
    {value : String}
    (certificate : Registration context initialState value) :
    (value, certificate.identifier) ∈
      certificate.finalState.stringTable.entries :=
  ToClight.registerString_result_mem certificate.registration

end Registration

end LeanCodegen.EmitC.LiteralStringLowering
