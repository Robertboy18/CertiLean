/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Body.Search
import CertiLean.EndToEnd.Body.Profile
import CertiLeanTest.EndToEnd.ToneOf.Callee
import CertiLeanExamples.FieldOf.Call
import CertiLeanTest.EndToEnd.FieldOf.Emitted
import CertiLeanExamples.CallChain.Mid
import CertiLeanExamples.EmptyByte.Certificate

/-!
# Tests of the body validator

`body_ready` proves `CalleeBodyReady` of real compiled bodies, each by one kernel evaluation of
`BodyModule.validate` and `BodyModule.validate_sound`:

* `tone`: a `switch` on a `uint8_t` parameter whose arms bind `UInt32` literals (scalar switch,
  scalar literals);
* `field`: an object projection and a `UInt32` unbox (projection, unbox);
* `leaf`: a box and a constructor with a field (box, constructor);
* `mid` and `fieldOf`: a call of a declaration of the module (module call);
* `literalChain n`: `n` lets of `UInt32` literals in the callee of `tone` (straight-line, size);
* `emptyByte`: `unreach` in every generated callee of the program of `emptyByte`, with the
  profile of the LP64 header (`BodyProfile.withLP64Header`), and `tone` with one arm replaced by
  `unreach` (unreachable).

Rejections: the validator computes `false` for wrong witnesses and for a mutated body, and
`body_ready` does not close the mutated body; the mutated node is the open goal it leaves. A
missing profile fact or call target leaves the nodes that need it as the open goals `hole1`,
`hole2`, ..., which a second `body_ready` closes.

Extern calls (`ExternGuard`). The dispatcher and header profiles have extern steps.
The result check accepts `UInt32.toFloat` with result `Float` and rejects `Float32`.
The dispatcher rejects `Float.toUSize` and `Nat.pow` for every target and result type.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Body

section Tone

open CertiLean.EndToEnd.ToneOf

/--
info: body_ready: 7 nodes, 0 holes
cases [value (leaf), value (leaf), value (leaf)]
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (toneCallee runtime) toneCode := by
  body_ready? { literal := some ⟨literalRefinement⟩ }

/-- The validator accepts the witness of `tone`. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    BodyModule.validate
      ({ literal := some ⟨literalRefinement⟩ } :
        BodyProfile checked runtime projectionIds header primitives)
      ({} : BodyModule checked functions) P (toneCallee runtime)
      (.cases [.value .leaf, .value .leaf, .value .leaf]) toneCode = true := by
  validate_rfl

/-- The validator rejects a witness with a missing arm. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    BodyModule.validate
      ({ literal := some ⟨literalRefinement⟩ } :
        BodyProfile checked runtime projectionIds header primitives)
      ({} : BodyModule checked functions) P (toneCallee runtime)
      (.cases [.value .leaf, .value .leaf]) toneCode = false := by
  validate_rfl

/-- The validator rejects a witness that reads the `let`s of the arms as `return`s. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    BodyModule.validate
      ({ literal := some ⟨literalRefinement⟩ } :
        BodyProfile checked runtime projectionIds header primitives)
      ({} : BodyModule checked functions) P (toneCallee runtime)
      (.cases [.leaf, .leaf, .leaf]) toneCode = false := by
  validate_rfl

/-- The validator rejects the witness of `tone` with a hole: `validate` requires no hole. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    BodyModule.validate
      ({ literal := some ⟨literalRefinement⟩ } :
        BodyProfile checked runtime projectionIds header primitives)
      ({} : BodyModule checked functions) P (toneCallee runtime)
      (.cases [.value .leaf, .hole, .value .leaf]) toneCode = false := by
  validate_rfl

/-- The body of `tone` with the discriminant of its `cases` replaced by a variable that the
emitter context of `tone` does not type. -/
def mutatedToneCode : Code .impure :=
  match toneCode with
  | .cases (.mk typeName resultType _ alternatives) =>
      .cases (.mk typeName resultType ⟨.num `_uniq 99⟩ alternatives)
  | code => code

/-- The validator rejects the mutated body under the witness of `tone`. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    BodyModule.validate
      ({ literal := some ⟨literalRefinement⟩ } :
        BodyProfile checked runtime projectionIds header primitives)
      ({} : BodyModule checked functions) P (toneCallee runtime)
      (.cases [.value .leaf, .value .leaf, .value .leaf]) mutatedToneCode = false := by
  validate_rfl

/-- `body_ready` does not close the mutated body: the mutated `cases` is the one goal it
leaves. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (ready :
      CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
        (toneCallee runtime) mutatedToneCode) :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (toneCallee runtime) mutatedToneCode := by
  fail_if_success (body_ready { literal := some ⟨literalRefinement⟩ }; done)
  body_ready { literal := some ⟨literalRefinement⟩ }
  case hole1 => exact ready

/-- Without the literal steps, the three literal `let`s are the open goals; `body_ready` with
the literal steps closes each. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (toneCallee runtime) toneCode := by
  body_ready {}
  case hole1 => body_ready { literal := some ⟨literalRefinement⟩ }
  case hole2 => body_ready { literal := some ⟨literalRefinement⟩ }
  case hole3 => body_ready { literal := some ⟨literalRefinement⟩ }

/-- `n` lets of `UInt32` literals, then a `return`: a straight-line body of `n + 1` nodes. -/
def literalChain : Nat → Code .impure
  | 0 => .return ⟨.num `_uniq 1⟩
  | n + 1 =>
      .let { fvarId := ⟨.num `_uniq (n + 2)⟩, binderName := `x, type := ImpureType.uint32,
             value := .lit (.uint32 (UInt32.ofNat n)) } (literalChain n)

/-- A straight-line body of 201 nodes in the callee of `tone`, by one kernel evaluation. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (toneCallee runtime) (literalChain 200) := by
  body_ready { literal := some ⟨literalRefinement⟩ }

end Tone

section FieldOf

open CertiLean.EndToEnd.FieldOf

/--
info: body_ready: 3 nodes, 0 holes
value (value (leaf))
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection P primitives functions
      (fieldCallee runtime) fieldCode := by
  body_ready?
    { projectionHeader := some ⟨rfl⟩, emittedProgram := some ⟨emittedProgram⟩,
      composites := some ⟨checked_composites⟩, boxing := some ⟨boxingRefinement⟩ }

/-- The validator rejects a call witness at the projection of `field`. -/
example {runtime : Concrete.Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives) :
    BodyModule.validate
      ({ projectionHeader := some ⟨rfl⟩, emittedProgram := some ⟨emittedProgram⟩,
         composites := some ⟨checked_composites⟩, boxing := some ⟨boxingRefinement⟩ } :
        BodyProfile checked runtime
          Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
          EndToEnd.Config.lp64InlineClosureFacts.header primitives)
      ({ targets := [CallTarget.ofLookup `CertiLean.EndToEnd.FieldOf.field fieldIdentifier
          fieldLowered.function (by simp [functions]) lookup_field
          (definitionNamesNodup_of programCertificate checked_input)] } :
        BodyModule checked functions)
      P (fieldCallee runtime) (.call 0 (.value .leaf)) fieldCode = false := by
  validate_rfl

/--
info: body_ready: 2 nodes, 0 holes
call 0 (leaf)
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds fieldDeclarations primitives functions
      (fieldOfCallee runtime) fieldOfCode := by
  body_ready? {} using
    { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.FieldOf.field fieldIdentifier
        fieldLowered.function (by simp [functions]) lookup_field
        (definitionNamesNodup_of programCertificate checked_input)] }

end FieldOf

section CallChain

open CertiLean.EndToEnd.CallChain

/--
info: body_ready: 3 nodes, 0 holes
value (value (leaf))
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    (boxingRefinement : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (leafCallee runtime) (EndToEnd.boxSomeCode boxLet) := by
  body_ready? BodyProfile.withLP64Header
    { scalarBoxingLayer := some ⟨boxing⟩, constructorLayer := some ⟨constructor⟩,
      boxing := some ⟨boxingRefinement⟩, littleEndian := some ⟨littleEndian⟩ }

/-- Over the fixed runtime `EndToEnd.dispatcher checked` and the top-half primitives, the
concrete profile `BodyProfile.dispatcher` certifies the body of `leaf`. -/
example {globals : GlobalInfo} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked (EndToEnd.dispatcher checked) EndToEnd.dispatcherIds P
      (Source.Model.prims.withPartialApply globals) functions
      (leafCallee (EndToEnd.dispatcher checked)) (EndToEnd.boxSomeCode boxLet) := by
  body_ready BodyProfile.dispatcher checked globals

/--
info: body_ready: 2 nodes, 0 holes
call 0 (leaf)
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds chainDeclarations primitives functions
      (midCallee runtime) midCode := by
  body_ready? {} using
    { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.leaf leafIdentifier
        leafLowered.function (by simp [functions]) lookup_leaf
        (definitionNamesNodup_of programCertificate checked_input)] }

/-- Without the call target, the call of `leaf` is the open goal. -/
example {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds chainDeclarations primitives functions
      (midCallee runtime) midCode := by
  body_ready {}
  case hole1 =>
    body_ready {} using
      { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.leaf leafIdentifier
          leafLowered.function (by simp [functions]) lookup_leaf
          (definitionNamesNodup_of programCertificate checked_input)] }

end CallChain

section Unreachable

open CertiLean.EndToEnd.EmptyByte

/--
info: body_ready: 1 nodes, 0 holes
leaf
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee checked runtime}
    (type : Expr) :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions callee
      (.unreach type) := by
  body_ready? BodyProfile.withLP64Header {}

/-- The validator rejects `unreach` without the header certificate of
`lean_internal_panic_unreachable`. -/
example {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee checked runtime}
    (type : Expr) :
    BodyModule.validate
      ({} : BodyProfile checked runtime projectionIds EndToEnd.Config.lp64Facts.header primitives)
      ({} : BodyModule checked functions) P callee .leaf (.unreach type) = false := by
  validate_rfl

/-- Without the header certificate, the `unreach` is the open goal; `body_ready` with the
profile of the LP64 header closes it. -/
example {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function} {callee : GeneratedCallee checked runtime}
    (type : Expr) :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions callee
      (.unreach type) := by
  body_ready {}
  case hole1 => body_ready BodyProfile.withLP64Header {}

end Unreachable

section ToneUnreachable

open CertiLean.EndToEnd.ToneOf

/-- An arm whose code is `unreach` at type `UInt32`. -/
def unreachableArm : Alt .impure → Alt .impure
  | .default _ => .default (.unreach ImpureType.uint32)
  | .ctorAlt info _ phase => .ctorAlt info (.unreach ImpureType.uint32) phase
  | alternative => alternative

/-- The body of `tone` with its second arm replaced by `unreach`. -/
def toneUnreachableCode : Code .impure :=
  match toneCode with
  | .cases (.mk typeName resultType discriminant alternatives) =>
      .cases (.mk typeName resultType discriminant (alternatives.modify 1 unreachableArm))
  | code => code

/--
info: body_ready: 6 nodes, 0 holes
cases [value (leaf), leaf, value (leaf)]
-/
#guard_msgs in
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (unreachableHeader :
      Nonempty (UnreachableHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context header))
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function} :
    CalleeBodyReady programCertificate checked runtime projectionIds P primitives functions
      (toneCallee runtime) toneUnreachableCode := by
  body_ready? { literal := some ⟨literalRefinement⟩, unreachableHeader := some ⟨unreachableHeader⟩ }

end ToneUnreachable

section ExternGuard

/-!
### The extern steps of the profiles of the top-half primitives

The call step of `Source.Model.prims` is the relation of the modeled externs
`Source.Model.Prim`, so `BodyProfile.dispatcher` and `BodyProfile.header` have the extern
steps (`externCalls`). The header row of `UInt32.toFloat` fixes its result type. For
`Float.toUSize` and `Nat.pow` neither a header row nor the other result tables give a type,
so `CallTarget.checkExtern_eq_false` rules out both calls.
-/

/-- `BodyProfile.dispatcher` has the extern steps, for every program and table of arities. -/
theorem dispatcher_externCalls (program : CheckedProgram) (globals : GlobalInfo) :
    (BodyProfile.dispatcher program globals).externCalls.isSome = true :=
  rfl

/-- `BodyProfile.header` has the extern steps, for every complete program, list of imports,
header build and table of arities. -/
theorem header_externCalls
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      GeneratedMain.InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    (globals : GlobalInfo) :
    (BodyProfile.header certified imports headerBuilt globals).externCalls.isSome = true :=
  rfl

-- The conversion returns a double. A single-precision result would give the wrong C type.
example :
    CallResultType.checkExtern [] ``UInt32.toFloat (.const ``Float []) = true ∧
    CallResultType.checkExtern [] ``UInt32.toFloat (.const ``Float32 []) = false := by
  decide +kernel

/-- The dispatcher rejects `Float.toUSize`, which has no result row, for every call
target, emitter context, module, arguments, types, function information and C name. -/
theorem dispatcher_checkExtern_toUSize (program : CheckedProgram) (globals : GlobalInfo)
    {functions : Name → Option Clight.Function} (target : CallTarget program functions)
    (directContext : Direct.Context) (P : List (Decl .impure))
    (arguments : Array (Arg .impure)) (type : Expr) (resultSurfaceType : Surface.CType)
    (info : Direct.FunctionInfo) (cName : String) :
    CallTarget.checkExtern (BodyProfile.dispatcher program globals) target directContext P
      ``Float.toUSize arguments type resultSurfaceType info cName = false :=
  CallTarget.checkExtern_eq_false _ target directContext arguments resultSurfaceType info cName
    (CallResultType.checkExtern_eq_false_of_rowOf? type
      (Option.isNone_iff_eq_none.mp (by decide +kernel)) (by decide +kernel))

/-- Under `BodyProfile.dispatcher`, the extern call check of `Nat.pow`, which has no row of the
header table and is no extern with a `Nat` object result that the check types
(`CallResultType.natObjectNames`, which has `Nat.add`, `Nat.sub` and `Nat.mul`), is `false` for
every call target, emitter context, module, arguments, types, function information and C name. -/
theorem dispatcher_checkExtern_natPow (program : CheckedProgram) (globals : GlobalInfo)
    {functions : Name → Option Clight.Function} (target : CallTarget program functions)
    (directContext : Direct.Context) (P : List (Decl .impure))
    (arguments : Array (Arg .impure)) (type : Expr) (resultSurfaceType : Surface.CType)
    (info : Direct.FunctionInfo) (cName : String) :
    CallTarget.checkExtern (BodyProfile.dispatcher program globals) target directContext P
      ``Nat.pow arguments type resultSurfaceType info cName = false :=
  CallTarget.checkExtern_eq_false _ target directContext arguments resultSurfaceType info cName
    (CallResultType.checkExtern_eq_false_of_rowOf? type
      (Option.isNone_iff_eq_none.mp (by decide +kernel)) (by decide +kernel))

end ExternGuard

section ScalarConstructor

/-- The constructor information of `Option.none` in Lean 4.35's impure LCNF: index `0`, no object,
`usize` or scalar field. -/
def noneInfo : CtorInfo :=
  { name := ``Option.none, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- A constructor with no runtime field and the index `2`, the shape of
`CertiLean.Tactic.NullaryTests.Shape.blank` (`tests/CertiLeanTest/Certify/Nullary.lean`),
which the emitter prints as `lean_box(2)`. -/
def blankInfo : CtorInfo :=
  { name := `Shape.blank, cidx := 2, size := 0, usize := 0, ssize := 0 }

/-- The constructor information of `Option.some`: index `1`, one object field. -/
def someInfo : CtorInfo :=
  { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- `let x : obj := info` with no argument. -/
def constructorLet (info : CtorInfo) : LetDecl .impure :=
  { fvarId := ⟨.num `_uniq 1⟩, binderName := `x, type := ImpureType.object,
    value := .ctor info #[] }

/-- The check of `scalarConstructor` accepts `none` under a profile with the box header and the
literal refinement. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    BodyProfile.checkScalarConstructor
      ({ literal := some ⟨literalRefinement⟩, boxHeader := some ⟨⟨boxHeader⟩⟩ } :
        BodyProfile checked runtime projectionIds runtimeHeader primitives)
      (constructorLet noneInfo) = true :=
  rfl

/-- The check of `scalarConstructor` accepts a constructor with no runtime field of index `2`,
whose C code is `lean_box(2)`. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    BodyProfile.checkScalarConstructor
      ({ literal := some ⟨literalRefinement⟩, boxHeader := some ⟨⟨boxHeader⟩⟩ } :
        BodyProfile checked runtime projectionIds runtimeHeader primitives)
      (constructorLet blankInfo) = true :=
  rfl

/-- The check of `scalarConstructor` rejects a constructor with an object field. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    BodyProfile.checkScalarConstructor
      ({ literal := some ⟨literalRefinement⟩, boxHeader := some ⟨⟨boxHeader⟩⟩ } :
        BodyProfile checked runtime projectionIds runtimeHeader primitives)
      (constructorLet someInfo) = false :=
  rfl

/-- A constructor with no runtime field of index `2 ^ 31`, whose literal does not fit the `int`
argument of `lean_box`. -/
def wideInfo : CtorInfo :=
  { name := `Wide.last, cidx := 2 ^ 31, size := 0, usize := 0, ssize := 0 }

/-- The check of `scalarConstructor` rejects a constructor with no runtime field of index
`2 ^ 31`. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    BodyProfile.checkScalarConstructor
      ({ literal := some ⟨literalRefinement⟩, boxHeader := some ⟨⟨boxHeader⟩⟩ } :
        BodyProfile checked runtime projectionIds runtimeHeader primitives)
      (constructorLet wideInfo) = false :=
  rfl

/-- The check of `scalarConstructor` rejects `none` under a profile without the box header. -/
example {runtime : Concrete.Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    BodyProfile.checkScalarConstructor
      ({ literal := some ⟨literalRefinement⟩ } :
        BodyProfile checked runtime projectionIds runtimeHeader primitives)
      (constructorLet noneInfo) = false :=
  rfl

/-- `none` lowers to `lean_box(0)`. -/
example : Clight1.BoxedScalarValue 0 (.ctor noneInfo #[]) :=
  .constructor (info := noneInfo) ⟨rfl, rfl, rfl⟩

/-- A constructor with no runtime field of index `2` lowers to `lean_box(2)`. -/
example : Clight1.BoxedScalarValue 2 (.ctor blankInfo #[]) :=
  .constructor (info := blankInfo) ⟨rfl, rfl, rfl⟩

/-- A constructor with no runtime field of index `2` does not lower to `lean_box(0)`: the index of
`BoxedScalarValue` is the constructor index. -/
example : ¬Clight1.BoxedScalarValue 0 (.ctor blankInfo #[]) := by
  intro valueShape
  generalize valueEq : (LetValue.ctor blankInfo #[] : LetValue .impure) = value at valueShape
  generalize indexEq : 0 = index at valueShape
  cases valueShape with
  | erased => cases valueEq
  | constructor =>
      cases valueEq
      exact absurd indexEq (by decide)

/-- A constructor with an object field does not lower to a boxed scalar. -/
example : ¬Clight1.BoxedScalarValue 1 (.ctor someInfo #[]) := by
  intro valueShape
  generalize valueEq : (LetValue.ctor someInfo #[] : LetValue .impure) = value at valueShape
  generalize 1 = index at valueShape
  cases valueShape with
  | erased => cases valueEq
  | constructor scalar =>
      cases valueEq
      exact absurd scalar.1 (by decide)

open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.Simulation CertiLean.EmitC.Clight1 in
/-- No checked source-stage lowering emits `lean_box(0)` for a `let` of the constructor of index
`2` with no runtime field: the emitted prefix of the `let` is `x = lean_box(2)`, and the literal
of a `BoxedScalarLetLowering` at the index `0` is `0`. -/
example {runtimeHeader : Program.HeaderBoundary} {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {header : BoxHeader.HeaderBoundaryCertificate clightContext runtimeHeader}
    {loweringState : ToClight.State} {declaration : LetDecl .impure}
    {destination : LetLocal directContext clightContext loweringState declaration}
    {fresh : ToClight.FreshTemporaryCertificate clightContext loweringState
      (RuntimeHeaderClight.objectPointerType clightContext)}
    (blank : declaration.value = .ctor blankInfo #[])
    (lowering : Clight1.BoxedScalarLetLowering header destination fresh 0) : False := by
  have valueShape : Clight1.BoxedScalarValue 2 declaration.value := by
    rw [blank]
    exact .constructor (info := blankInfo) ⟨rfl, rfl, rfl⟩
  obtain ⟨literal, indexEmission, prefixEmission⟩ :=
    valueShape.emitLet_eq destination.typeEmission lowering.prefixEmission
  have same := lowering.prefixEmission.symm.trans prefixEmission
  obtain ⟨type, shape⟩ := Direct.natLiteral_shape _ _ _ lowering.indexEmission
  obtain ⟨type', shape'⟩ := Direct.natLiteral_shape _ _ _ indexEmission
  rw [shape'] at same
  rw [shape] at same
  simp [Clight1.boxedScalarLetSurfaceStatement, Direct.boxCall, Direct.runtimeCallWithPrototype]
    at same

/-- In the source model, `none` keeps the state and yields the boxed scalar `0`. -/
example {primitives : CertiLean.Runtime.Primitives} {state state' : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : EvalLet (CertiLean.Runtime.model primitives) state ImpureType.object
      (.ctor noneInfo #[]) state' result) :
    state' = state ∧ result = .tagged 0 :=
  Clight1.BoxedScalarValue.evalLet_result (.constructor (info := noneInfo) ⟨rfl, rfl, rfl⟩) step

/-- In the source model, the constructor of index `2` keeps the state and yields the boxed
scalar `2`. -/
example {primitives : CertiLean.Runtime.Primitives} {state state' : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : EvalLet (CertiLean.Runtime.model primitives) state ImpureType.object
      (.ctor blankInfo #[]) state' result) :
    state' = state ∧ result = .tagged 2 :=
  Clight1.BoxedScalarValue.evalLet_result (.constructor (info := blankInfo) ⟨rfl, rfl, rfl⟩)
    step

end ScalarConstructor

end CertiLeanTest.Body

/-! ## The node lemmas at `counted = false`

The exact statements of the node lemmas of the body validator before the counted check
(`BodyProfile.checkValue_sound`, `BodyProfile.checkScalarConstructor_sound`,
`BodyProfile.checkValueNode_sound`, `BodyProfile.checkSetters_sound`,
`BodyModule.checkCall_sound`, `checkCases_sound`) and of the retired `BodyModule.checkArms_sound`
(with `BodyModule.checkArmsAt … false` for the retired `BodyModule.checkArms`), each proved by the
lemma at `counted = false`. -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

section CountedFalse

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime}

/-- The statement of `BodyProfile.checkValue_sound` before the counted check. -/
example
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkValue declaration = true)
    (nextReady :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee next) :
    CalleeBodyReady certified program runtime projectionIds P primitives functions callee
      (.let declaration next) :=
  BodyProfile.checkValue_sound (counted := false) checked nextReady

/-- The statement of `BodyProfile.checkScalarConstructor_sound` before the counted check. -/
example
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkScalarConstructor declaration = true)
    (nextReady :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee next) :
    CalleeBodyReady certified program runtime projectionIds P primitives functions callee
      (.let declaration next) :=
  BodyProfile.checkScalarConstructor_sound (counted := false) checked nextReady

/-- The statement of `BodyProfile.checkValueNode_sound` before the counted check. -/
example
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkValueNode declaration = true)
    (nextReady :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee next) :
    CalleeBodyReady certified program runtime projectionIds P primitives functions callee
      (.let declaration next) :=
  BodyProfile.checkValueNode_sound (counted := false) checked nextReady

/-- The statement of `BodyProfile.checkSetters_sound` before the counted check. -/
example
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : profile.checkSetters declaration = true)
    (nextReady :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee
        (ScalarSetChain.strip declaration.fvarId next)) :
    CalleeBodyReady certified program runtime projectionIds P primitives functions callee
      (.let declaration next) :=
  BodyProfile.checkSetters_sound (counted := false) checked nextReady

/-- The statement of `BodyModule.checkCall_sound` before the counted check. -/
example
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {index : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    (checked : module.checkCall profile P callee index declaration next = true)
    (nextReady :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee next) :
    CalleeBodyReady certified program runtime projectionIds P primitives functions callee
      (.let declaration next) :=
  BodyModule.checkCall_sound (counted := false) checked nextReady

/-- The statement of `checkCases_sound` before the counted check. -/
example {typeName : Name} {resultType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    (checked : checkCases callee.toJoinedCallee discriminant alternatives = true)
    (armsReady :
      ∀ alternative ∈ alternatives,
        CalleeBodyReady certified program runtime projectionIds P primitives functions callee
          alternative.getCode) :
    CalleeBodyReady certified program runtime projectionIds P primitives functions callee
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) :=
  checkCases_sound (counted := false) checked armsReady

/-- The statement of the retired `BodyModule.checkArms_sound`, with the retired
`BodyModule.checkArms` written as `BodyModule.checkArmsAt` at `counted = false` and the retired
module (its call table `targets`) written as `BodyModule.ofTargets targets`, a module without
statics. -/
example
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {targets : List (CallTarget program functions)} :
    ∀ (arms : List BodyWitness) (alternatives : List (Alt .impure)),
      (∀ hole ∈ BodyWitness.armHoles arms alternatives,
        CalleeBodyReady certified program runtime projectionIds P primitives functions callee
          hole) →
      (BodyModule.ofTargets targets).checkArmsAt profile P callee false arms alternatives = true →
      ∀ alternative ∈ alternatives,
        CalleeBodyReady certified program runtime projectionIds P primitives functions callee
          alternative.getCode :=
  BodyModule.checkArmsAt_sound (counted := false) (module := .ofTargets targets)

end CountedFalse

end CertiLean.CompCert.V318.Concrete.Runtime
