/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Box

/-!
# Pinned Clight shape of inline natural-literal helpers

This module records the CompCert 3.18 Clight of the Lean 4.37.0
runtime-header definitions used by small natural literals:

* `lean_usize_to_nat`;
* `lean_unsigned_to_nat`.

The definitions below follow CompCert 3.18's x86_64 `clightgen` output: they retain the LP64
maximum-`size_t` expression, both generated call temporaries, the source argument types at each
call, and the call/return statement association.

The 32-bit maximum expression follows the same C definition
`SIZE_MAX >> 1`; the CompCert composition selects the pinned LP64
branch.
-/

@[expose] public section

namespace CertiLean.EmitC.LiteralInlineClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ToClight (Result)

export CertiLean.EmitC.ScalarClight (signedIntType)

export CertiLean.EmitC.InitializationHeaderClight (uint32Type objectPointerType)

/-- The Clight type of `size_t` on the context's target (`InitializationHeaderClight.sizeType`):
`unsigned int` for 32-bit pointers and `unsigned long` otherwise. -/
def sizeType (context : ToClight.Context) : Clight.CType :=
  InitializationHeaderClight.sizeType context

/-- The C name `lean_usize_to_nat`. -/
def usizeToNatName : String :=
  "lean_usize_to_nat"

/-- The C name `lean_unsigned_to_nat`. -/
def unsignedToNatName : String :=
  "lean_unsigned_to_nat"

/-- The C name `lean_big_usize_to_nat`. -/
def bigUSizeToNatName : String :=
  "lean_big_usize_to_nat"

/-- The Clight identifiers used by the two inline helper bodies: the functions `lean_usize_to_nat`,
`lean_unsigned_to_nat` and `lean_big_usize_to_nat`, the parameter `n` of both bodies, and the two
call temporaries. -/
structure Identifiers where
  usizeToNat : Clight.Ident
  unsignedToNat : Clight.Ident
  parameter : Clight.Ident
  bigUSizeToNat : Clight.Ident
  firstCallTemporary : Clight.Ident
  secondCallTemporary : Clight.Ident

set_option backward.match.sparseCases false in
/-- Resolves `Identifiers` through the context: the three function names and `n` by
`context.identifier`, the two call temporaries by `context.freshIdentifier 0` and
`context.freshIdentifier 1`. Fails at the first one the context lacks. -/
def identifiers (context : ToClight.Context) : Result Identifiers := do
  let some usizeToNat := context.identifier usizeToNatName
    | throw (.missingIdentifier usizeToNatName)
  let some unsignedToNat := context.identifier unsignedToNatName
    | throw (.missingIdentifier unsignedToNatName)
  let some parameter := context.identifier "n"
    | throw (.missingIdentifier "n")
  let some bigUSizeToNat := context.identifier bigUSizeToNatName
    | throw (.missingIdentifier bigUSizeToNatName)
  let some firstCallTemporary := context.freshIdentifier 0
    | throw (.missingFreshIdentifier 0)
  let some secondCallTemporary := context.freshIdentifier 1
    | throw (.missingFreshIdentifier 1)
  pure {
    usizeToNat
    unsignedToNat
    parameter
    bigUSizeToNat
    firstCallTemporary
    secondCallTemporary
  }

/-- The Clight function type `lean_object *(unsigned)` of `lean_unsigned_to_nat`. -/
def unsignedToNatFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [uint32Type] (objectPointerType context)
    Clight.defaultCallingConvention

/-- The Clight expression naming `lean_box` (`initialization.box`) at its type
`lean_object *(size_t)`, the callee of the small branch of `lean_usize_to_nat`. -/
def boxFunctionExpression
    (context : ToClight.Context)
    (initialization : InitializationHeaderClight.Identifiers) :
    Clight.Expr :=
  .variable initialization.box
    (InitializationHeaderClight.boxFunctionType context)

/-- The Clight expression naming `lean_usize_to_nat` at its type `lean_object *(size_t)`
(`InitializationHeaderClight.boxFunctionType`), the callee of `lean_unsigned_to_nat`. -/
def usizeToNatFunctionExpression
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.usizeToNat (InitializationHeaderClight.boxFunctionType context)

/-- The Clight expression naming `lean_big_usize_to_nat` at its type `lean_object *(size_t)`
(`InitializationHeaderClight.boxFunctionType`), the callee of the large branch of
`lean_usize_to_nat`. -/
def bigUSizeToNatFunctionExpression
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.bigUSizeToNat (InitializationHeaderClight.boxFunctionType context)

/-- `SIZE_MAX` of the target as a Clight constant of type `size_t`: the 32-bit integer constant
`4294967295` for 32-bit pointers and the long constant `18446744073709551615` otherwise. -/
def sizeMaximumExpression
    (context : ToClight.Context) : Clight.Expr :=
  if context.target.pointerBits = 32 then
    .constInt (UInt32.ofNat 4294967295) (sizeType context)
  else
    .constLong (UInt64.ofNat 18446744073709551615)
      (sizeType context)

/-- `LEAN_MAX_SMALL_NAT`, which `lean.h` defines as `(SIZE_MAX >> 1)`: `sizeMaximumExpression`
shifted right by the `int` constant one, at type `size_t`. -/
def smallNatLimitExpression
    (context : ToClight.Context) : Clight.Expr :=
  .binary .shiftRight
    (sizeMaximumExpression context)
    InitializationHeaderClight.one
    (sizeType context)

/-- The condition `n <= LEAN_MAX_SMALL_NAT` of `lean_usize_to_nat`, at type `int`. -/
def smallNatCondition
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .binary .lessEqual
    (.tempVariable ids.parameter (sizeType context))
    (smallNatLimitExpression context)
    signedIntType

/-- The small branch of `lean_usize_to_nat`: the call `lean_box(n)` into the first call
temporary, then the return of that temporary. -/
def usizeToNatSmallBranch
    (context : ToClight.Context)
    (initialization : InitializationHeaderClight.Identifiers)
    (ids : Identifiers) : Clight.Statement :=
  .sequence
    (.call (some ids.firstCallTemporary)
      (boxFunctionExpression context initialization)
      [.tempVariable ids.parameter (sizeType context)])
    (.return
      (some
        (.tempVariable ids.firstCallTemporary
          (objectPointerType context))))

/-- The large branch of `lean_usize_to_nat`: the call `lean_big_usize_to_nat(n)` into the second
call temporary, then the return of that temporary. -/
def usizeToNatLargeBranch
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Statement :=
  .sequence
    (.call (some ids.secondCallTemporary)
      (bigUSizeToNatFunctionExpression context ids)
      [.tempVariable ids.parameter (sizeType context)])
    (.return
      (some
        (.tempVariable ids.secondCallTemporary
          (objectPointerType context))))

/-- The internal Clight body of `lean_usize_to_nat`: parameter `n` of type `size_t`, the two
call temporaries (the second listed first), and the body that runs the small branch when
`n <= LEAN_MAX_SMALL_NAT` and the large branch otherwise. -/
def usizeToNatFunction
    (context : ToClight.Context)
    (initialization : InitializationHeaderClight.Identifiers)
    (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType context
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.parameter, sizeType context)]
  variables := []
  temporaries := [
    (ids.secondCallTemporary, objectPointerType context),
    (ids.firstCallTemporary, objectPointerType context)
  ]
  body :=
    .ifThenElse
      (smallNatCondition context ids)
      (usizeToNatSmallBranch context initialization ids)
      (usizeToNatLargeBranch context ids)

/-- The internal Clight body of `lean_unsigned_to_nat`: parameter `n` of type `unsigned`, one call
temporary, and the call `lean_usize_to_nat(n)` with the argument at its source type `unsigned`,
whose result it returns. -/
def unsignedToNatFunction
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType context
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.parameter, uint32Type)]
  variables := []
  temporaries := [
    (ids.firstCallTemporary, objectPointerType context)
  ]
  body :=
    .sequence
      (.call (some ids.firstCallTemporary)
        (usizeToNatFunctionExpression context ids)
        [.tempVariable ids.parameter uint32Type])
      (.return
        (some
          (.tempVariable ids.firstCallTemporary
            (objectPointerType context))))

/-- The Clight external fundef of `lean_big_usize_to_nat`, of type `lean_object *(size_t)` under
the default calling convention. -/
def bigUSizeToNatFundef
    (context : ToClight.Context) : Clight.Fundef :=
  .external
    (ToClight.externalFunction context bigUSizeToNatName
      (ToClight.externalSignature
        [sizeType context]
        (objectPointerType context)
        Clight.defaultCallingConvention))
    [sizeType context]
    (objectPointerType context)
    Clight.defaultCallingConvention

/--
Successful identifier resolution records every atom-table and temporary-table
fact used by the exact inline helper bodies.
-/
structure IdentifierCertificate
    (context : ToClight.Context)
    (ids : Identifiers) : Prop where
  usizeToNatIdentifier_eq :
    context.identifier usizeToNatName = some ids.usizeToNat
  unsignedToNatIdentifier_eq :
    context.identifier unsignedToNatName = some ids.unsignedToNat
  parameterIdentifier_eq :
    context.identifier "n" = some ids.parameter
  bigUSizeToNatIdentifier_eq :
    context.identifier bigUSizeToNatName = some ids.bigUSizeToNat
  firstCallTemporaryIdentifier_eq :
    context.freshIdentifier 0 = some ids.firstCallTemporary
  secondCallTemporaryIdentifier_eq :
    context.freshIdentifier 1 = some ids.secondCallTemporary

/-- When `identifiers context = .ok ids`, each of the six identifiers of `ids` is the one the
context resolves (`IdentifierCertificate context ids`). -/
theorem identifierCertificate_of_identifiers
    (context : ToClight.Context)
    (ids : Identifiers)
    (resolved : identifiers context = .ok ids) :
    IdentifierCertificate context ids := by
  unfold identifiers at resolved
  cases usizeToNatResult : context.identifier usizeToNatName with
  | none =>
      simp only [usizeToNatResult] at resolved
      cases resolved
  | some usizeToNat =>
      cases unsignedToNatResult :
          context.identifier unsignedToNatName with
      | none =>
          simp only [usizeToNatResult, unsignedToNatResult] at resolved
          cases resolved
      | some unsignedToNat =>
          cases parameterResult : context.identifier "n" with
          | none =>
              simp only [usizeToNatResult, unsignedToNatResult,
                parameterResult] at resolved
              cases resolved
          | some parameter =>
              cases bigUSizeToNatResult :
                  context.identifier bigUSizeToNatName with
              | none =>
                  simp only [usizeToNatResult, unsignedToNatResult,
                    parameterResult, bigUSizeToNatResult] at resolved
                  cases resolved
              | some bigUSizeToNat =>
                  cases firstCallTemporaryResult :
                      context.freshIdentifier 0 with
                  | none =>
                      simp only [usizeToNatResult, unsignedToNatResult,
                        parameterResult, bigUSizeToNatResult,
                        firstCallTemporaryResult] at resolved
                      cases resolved
                  | some firstCallTemporary =>
                      cases secondCallTemporaryResult :
                          context.freshIdentifier 1 with
                      | none =>
                          simp only [usizeToNatResult,
                            unsignedToNatResult, parameterResult,
                            bigUSizeToNatResult,
                            firstCallTemporaryResult,
                            secondCallTemporaryResult] at resolved
                          cases resolved
                      | some secondCallTemporary =>
                          simp only [usizeToNatResult,
                            unsignedToNatResult, parameterResult,
                            bigUSizeToNatResult,
                            firstCallTemporaryResult,
                            secondCallTemporaryResult, Pure.pure,
                            Except.pure] at resolved
                          injection resolved with ids_eq
                          subst ids
                          exact {
                            usizeToNatIdentifier_eq := usizeToNatResult
                            unsignedToNatIdentifier_eq :=
                              unsignedToNatResult
                            parameterIdentifier_eq := parameterResult
                            bigUSizeToNatIdentifier_eq :=
                              bigUSizeToNatResult
                            firstCallTemporaryIdentifier_eq :=
                              firstCallTemporaryResult
                            secondCallTemporaryIdentifier_eq :=
                              secondCallTemporaryResult
                          }

/--
Header membership and atom-table facts for both inline helpers and the
one external operation reached by their large branch.
-/
structure HeaderBoundaryCertificate
    (context : ToClight.Context)
    (header : Program.HeaderBoundary)
    (initialization : InitializationHeaderClight.Identifiers)
    (ids : Identifiers) : Prop where
  usizeToNatIdentifier_eq :
    context.identifier usizeToNatName = some ids.usizeToNat
  unsignedToNatIdentifier_eq :
    context.identifier unsignedToNatName = some ids.unsignedToNat
  parameterIdentifier_eq :
    context.identifier "n" = some ids.parameter
  bigUSizeToNatIdentifier_eq :
    context.identifier bigUSizeToNatName = some ids.bigUSizeToNat
  firstCallTemporaryIdentifier_eq :
    context.freshIdentifier 0 = some ids.firstCallTemporary
  secondCallTemporaryIdentifier_eq :
    context.freshIdentifier 1 = some ids.secondCallTemporary
  boxMember :
    (initialization.box,
      .function
        (.internal
          (InitializationHeaderClight.boxFunction
            context initialization))) ∈
      header.definitions
  usizeToNatMember :
    (ids.usizeToNat,
      .function
        (.internal (usizeToNatFunction context initialization ids))) ∈
      header.definitions
  unsignedToNatMember :
    (ids.unsignedToNat,
      .function (.internal (unsignedToNatFunction context ids))) ∈
      header.definitions
  bigUSizeToNatMember :
    (ids.bigUSizeToNat,
      .function (bigUSizeToNatFundef context)) ∈
      header.definitions

/-- The definitions of the Clight program `program` contain the internal bodies of `lean_box`,
`lean_usize_to_nat` and `lean_unsigned_to_nat` and the external fundef of
`lean_big_usize_to_nat`, at the identifiers of `initialization` and `ids`. -/
structure ProgramInputCertificate
    (context : ToClight.Context)
    (program : Clight.ProgramInput)
    (initialization : InitializationHeaderClight.Identifiers)
    (ids : Identifiers) : Prop where
  boxMember :
    (initialization.box,
      .function
        (.internal
          (InitializationHeaderClight.boxFunction
            context initialization))) ∈
      program.definitions
  usizeToNatMember :
    (ids.usizeToNat,
      .function
        (.internal (usizeToNatFunction context initialization ids))) ∈
      program.definitions
  unsignedToNatMember :
    (ids.unsignedToNat,
      .function (.internal (unsignedToNatFunction context ids))) ∈
      program.definitions
  bigUSizeToNatMember :
    (ids.bigUSizeToNat,
      .function (bigUSizeToNatFundef context)) ∈
      program.definitions

end CertiLean.EmitC.LiteralInlineClight
