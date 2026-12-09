/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Box

/-!
# Pinned Clight shape of inline natural-literal helpers

This module records the CompCert 3.18 Clight generated from the Lean 4.35.0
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

namespace LeanCodegen.EmitC.LiteralInlineClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

export LeanCodegen.EmitC.ToClight (Result)

export LeanCodegen.EmitC.ScalarClight (signedIntType)

export LeanCodegen.EmitC.InitializationHeaderClight (uint32Type objectPointerType)

def sizeType (context : ToClight.Context) : Clight.CType :=
  InitializationHeaderClight.sizeType context

def usizeToNatName : String :=
  "lean_usize_to_nat"

def unsignedToNatName : String :=
  "lean_unsigned_to_nat"

def bigUSizeToNatName : String :=
  "lean_big_usize_to_nat"

structure Identifiers where
  usizeToNat : Clight.Ident
  unsignedToNat : Clight.Ident
  parameter : Clight.Ident
  bigUSizeToNat : Clight.Ident
  firstCallTemporary : Clight.Ident
  secondCallTemporary : Clight.Ident

set_option backward.match.sparseCases false in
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

def usizeToNatFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [sizeType context] (objectPointerType context)
    Clight.defaultCallingConvention

def unsignedToNatFunctionType
    (context : ToClight.Context) : Clight.CType :=
  .function [uint32Type] (objectPointerType context)
    Clight.defaultCallingConvention

def boxFunctionExpression
    (context : ToClight.Context)
    (initialization : InitializationHeaderClight.Identifiers) :
    Clight.Expr :=
  .variable initialization.box
    (InitializationHeaderClight.boxFunctionType context)

def usizeToNatFunctionExpression
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.usizeToNat (usizeToNatFunctionType context)

def bigUSizeToNatFunctionExpression
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .variable ids.bigUSizeToNat (usizeToNatFunctionType context)

def sizeMaximumExpression
    (context : ToClight.Context) : Clight.Expr :=
  if context.target.pointerBits = 32 then
    .constInt (UInt32.ofNat 4294967295) (sizeType context)
  else
    .constLong (UInt64.ofNat 18446744073709551615)
      (sizeType context)

def smallNatLimitExpression
    (context : ToClight.Context) : Clight.Expr :=
  .binary .shiftRight
    (sizeMaximumExpression context)
    InitializationHeaderClight.one
    (sizeType context)

def smallNatCondition
    (context : ToClight.Context)
    (ids : Identifiers) : Clight.Expr :=
  .binary .lessEqual
    (.tempVariable ids.parameter (sizeType context))
    (smallNatLimitExpression context)
    signedIntType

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

end LeanCodegen.EmitC.LiteralInlineClight
