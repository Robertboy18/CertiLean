/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Header.Inline.NatAddDefinitions
import LeanCodegen.Runtime.Header.Inline.NatSubDefinitions

/-!
# The definitions of the `Nat` arithmetic of `lean.h` in a lowered unit

`lean_nat_add` and `lean_nat_sub` (lean.h:1658-1663, :1665-1676, Lean 4.35.0), which `lean.h`
defines `static inline`, have Clight1 bodies (`NatAddClight.clight1NatAddFunction`,
`NatSubClight.clight1NatSubFunction`). `definitionsIn` gives, for each kind of a selection of
`Kind.all`, the external slow path that its body calls (`lean_nat_big_add`, `lean_nat_big_sub`,
lean.h:1618-1619), as `ToClight.lowerFunctionDeclaration` lowers its prototype, and the Clight1
body over the identifiers of its C names in the context (`Kind.functionIn`). The bodies also call
`lean_is_scalar`, `lean_unbox`, `lean_box` and `lean_usize_to_nat`, which the unit takes from the
header.
-/

namespace LeanCodegen.EmitC.NatArithClight

open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC

/-- The `Nat` functions of `lean.h` with a Clight1 body: `lean_nat_add` and `lean_nat_sub`. -/
inductive Kind
  | add
  | sub
  deriving DecidableEq, Repr

/-- The kinds, `lean_nat_add` first. -/
def Kind.all : List Kind := [.add, .sub]

/-- The C symbol of a kind. -/
def Kind.symbol : Kind → String
  | .add => "lean_nat_add"
  | .sub => "lean_nat_sub"

/-- The C symbol of the slow path of a kind. -/
def Kind.bigName : Kind → String
  | .add => "lean_nat_big_add"
  | .sub => "lean_nat_big_sub"

/-- The identifiers of `lean_nat_add` in `context`: those of `lean_is_scalar`, `lean_unbox`,
`lean_usize_to_nat` and `lean_nat_big_add`, of the parameters `a1` and `a2` and of the
temporaries `_t'1` to `_t'7`, named `lean_header_temporary_*`. It fails with
`missingIdentifier` when `context` has no identifier for one of these names. -/
def addIdentifiersIn (context : ToClight.Context) : ToClight.Result NatAddClight.Identifiers := do
  let ident := UIntHeaderClight.identifierIn context
  pure { isScalar := ← ident NatCompareClight.isScalarName
         unbox := ← ident NatCompareClight.unboxName
         usizeToNat := ← ident "lean_usize_to_nat"
         big := ← ident Kind.add.bigName
         first := ← ident "a1"
         second := ← ident "a2"
         firstUnboxTemporary := ← ident "lean_header_temporary_first_unbox"
         secondUnboxTemporary := ← ident "lean_header_temporary_second_unbox"
         sumTemporary := ← ident "lean_header_temporary_sum"
         callTemporary := ← ident "lean_header_temporary_call"
         firstScalarTemporary := ← ident "lean_header_temporary_first_scalar"
         scalarsTemporary := ← ident "lean_header_temporary_scalars"
         secondScalarTemporary := ← ident "lean_header_temporary_second_scalar" }

/-- The identifiers of `lean_nat_sub` in `context`: those of `lean_is_scalar`, `lean_unbox`,
`lean_box` and `lean_nat_big_sub`, of the parameters `a1` and `a2`, of the locals `n1` and `n2`
and of the temporaries `_t'1` to `_t'8`, named `lean_header_temporary_*`. It fails with
`missingIdentifier` when `context` has no identifier for one of these names. -/
def subIdentifiersIn (context : ToClight.Context) : ToClight.Result NatSubClight.Identifiers := do
  let ident := UIntHeaderClight.identifierIn context
  pure { isScalar := ← ident NatCompareClight.isScalarName
         unbox := ← ident NatCompareClight.unboxName
         box := ← ident "lean_box"
         big := ← ident Kind.sub.bigName
         first := ← ident "a1"
         second := ← ident "a2"
         firstValue := ← ident "n1"
         secondValue := ← ident "n2"
         firstUnboxTemporary := ← ident "lean_header_temporary_first_unbox"
         secondUnboxTemporary := ← ident "lean_header_temporary_second_unbox"
         zeroTemporary := ← ident "lean_header_temporary_zero"
         differenceTemporary := ← ident "lean_header_temporary_difference"
         callTemporary := ← ident "lean_header_temporary_call"
         firstScalarTemporary := ← ident "lean_header_temporary_first_scalar"
         scalarsTemporary := ← ident "lean_header_temporary_scalars"
         secondScalarTemporary := ← ident "lean_header_temporary_second_scalar" }

/-- The Clight1 function of a kind in `context`, at `ToClight.pointerType context.leanObjectType`
over the identifiers of `addIdentifiersIn` or `subIdentifiersIn`. -/
def Kind.functionIn (context : ToClight.Context) : Kind → ToClight.Result Clight.Function
  | .add => do
    pure (NatAddClight.clight1NatAddFunction (ToClight.pointerType context.leanObjectType)
      (← addIdentifiersIn context))
  | .sub => do
    pure (NatSubClight.clight1NatSubFunction (ToClight.pointerType context.leanObjectType)
      (← subIdentifiersIn context))

/-- The definitions of `kind` in `context`: the external slow path at
`lean_object * (lean_object *, lean_object *)` (`IntArithClight.bigExternal`), then the Clight1
function `kind.functionIn context` at the identifier of `kind.symbol`. -/
def kindDefinitions (context : ToClight.Context) (kind : Kind) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let pointer := ToClight.pointerType context.leanObjectType
  let symbol ← UIntHeaderClight.identifierIn context kind.symbol
  let big ← UIntHeaderClight.identifierIn context kind.bigName
  let function ← kind.functionIn context
  pure [(big, .function (.external
      (IntArithClight.bigExternal context kind.bigName [pointer, pointer])
      [pointer, pointer] pointer Clight.defaultCallingConvention)),
    (symbol, .function (.internal function))]

/-- The definitions of the kinds `selected` in `context`: `kindDefinitions` of each, in order. -/
def definitionsIn (context : ToClight.Context) (selected : List Kind) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  pure (← selected.mapM (kindDefinitions context)).flatten

end LeanCodegen.EmitC.NatArithClight
