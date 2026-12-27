/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.AddDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.BitwiseDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.DivDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.MulDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.ShiftDefinitions
public import CertiLean.Runtime.Header.Inline.Nat.XorDefinitions

/-!
# The definitions of the `Nat` arithmetic of `lean.h` in a lowered unit

`lean_nat_add`, `lean_nat_sub`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_mul`, `lean_nat_land`,
`lean_nat_lor`, `lean_nat_lxor` and `lean_nat_shiftr` (lean.h:1731-1736, :1738-1749, :1767-1778,
:1794-1805, :1751-1765, :1853-1859, :1861-1867, :1869-1875, :1910-1919, Lean 4.37.0), which `lean.h`
defines `static inline`, have Clight1 bodies (`NatAddClight.clight1NatAddFunction`,
`NatSubClight.clight1NatSubFunction`, `Division.function`, `NatMulClight.function`,
`TaggedBitwise.function`, `xorFunction`, `shiftRightFunction`). `definitionsIn` gives, for each kind
of a selection of `Kind.all`, the external slow path that its body calls (`lean_nat_big_add`,
`lean_nat_big_sub`, `lean_nat_big_div`, `lean_nat_big_mod`, `lean_nat_big_mul`, `lean_nat_big_land`,
`lean_nat_big_lor`, `lean_nat_big_xor`, `lean_nat_big_shiftr`, lean.h:1691-1693, :1695, :1697,
:1701-1703, :1878), as `ToClight.lowerFunctionDeclaration` lowers its prototype, the external
`lean_nat_overflow_mul` (lean.h:1694) of `lean_nat_mul` (`Kind.overflowDefinitions`), and the
Clight1 body over the identifiers of its C names in the context (`Kind.functionIn`). The bodies also
call `lean_is_scalar`, `lean_unbox`, `lean_box` and `lean_usize_to_nat`, which the unit takes from
the header.
-/

@[expose] public section

namespace CertiLean.EmitC.NatArithClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The `Nat` functions of `lean.h` with a Clight1 body: `lean_nat_add`, `lean_nat_sub`,
`lean_nat_div`, `lean_nat_mod`, `lean_nat_mul`, `lean_nat_land`, `lean_nat_lor`,
`lean_nat_lxor` and `lean_nat_shiftr`. -/
inductive Kind
  | add
  | sub
  | div
  | mod
  | mul
  | land
  | lor
  | xor
  | shiftRight
  deriving DecidableEq, Repr

/-- The kinds, `lean_nat_add` first. -/
def Kind.all : List Kind := [.add, .sub, .div, .mod, .mul, .land, .lor, .xor, .shiftRight]

/-- The C symbol of a kind. -/
def Kind.symbol : Kind → String
  | .add => "lean_nat_add"
  | .sub => "lean_nat_sub"
  | .div => "lean_nat_div"
  | .mod => "lean_nat_mod"
  | .mul => "lean_nat_mul"
  | .land => "lean_nat_land"
  | .lor => "lean_nat_lor"
  | .xor => "lean_nat_lxor"
  | .shiftRight => "lean_nat_shiftr"

/-- The C symbol of the slow path of a kind. -/
def Kind.bigName : Kind → String
  | .add => "lean_nat_big_add"
  | .sub => "lean_nat_big_sub"
  | .div => "lean_nat_big_div"
  | .mod => "lean_nat_big_mod"
  | .mul => "lean_nat_big_mul"
  | .land => "lean_nat_big_land"
  | .lor => "lean_nat_big_lor"
  | .xor => "lean_nat_big_xor"
  | .shiftRight => "lean_nat_big_shiftr"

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

/-- The identifiers of `lean_nat_sub`, `lean_nat_div`, `lean_nat_mod`, `lean_nat_land`,
`lean_nat_lor` or `lean_nat_lxor` (`kind`, whose bodies share them) in `context`: those of
`lean_is_scalar`, `lean_unbox`, `lean_box` and the slow path `kind.bigName`, of the parameters `a1`
and `a2`, of the locals `n1` and `n2` and of the temporaries `_t'1` to `_t'8`, named
`lean_header_temporary_*` (the bodies of `lean_nat_land` and `lean_nat_lor` use the scalar tests,
the slow path, the parameters and four of the temporaries). It fails with `missingIdentifier` when
`context` has no identifier for one of these names. -/
def subIdentifiersIn (context : ToClight.Context) (kind : Kind) :
    ToClight.Result NatSubClight.Identifiers := do
  let ident := UIntHeaderClight.identifierIn context
  pure { isScalar := ← ident NatCompareClight.isScalarName
         unbox := ← ident NatCompareClight.unboxName
         box := ← ident "lean_box"
         big := ← ident kind.bigName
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

/-- The identifiers of `lean_nat_shiftr` in `context`: those of `subIdentifiersIn` at
`.shiftRight` with the locals `s1`, `s2` and `r` of its body. It fails with `missingIdentifier`
when `context` has no identifier for one of these names. -/
def shiftIdentifiersIn (context : ToClight.Context) : ToClight.Result ShiftIdentifiers := do
  let ident := UIntHeaderClight.identifierIn context
  let ids ← subIdentifiersIn context .shiftRight
  pure { toIdentifiers := { ids with firstValue := ← ident "s1", secondValue := ← ident "s2" }
         shifted := ← ident "r" }

/-- The identifiers of `lean_nat_mul` in `context`: those of `lean_is_scalar`, `lean_unbox`,
`lean_box`, `lean_nat_big_mul` and `lean_nat_overflow_mul`, of the parameters `a1` and `a2`, of
the locals `n1`, `n2` and `r` and of the temporaries `_t'1` to `_t'9`, named
`lean_header_temporary_*`. It fails with `missingIdentifier` when `context` has no identifier for
one of these names. -/
def mulIdentifiersIn (context : ToClight.Context) : ToClight.Result NatMulClight.Identifiers := do
  let ident := UIntHeaderClight.identifierIn context
  pure { isScalar := ← ident NatCompareClight.isScalarName
         unbox := ← ident NatCompareClight.unboxName
         box := ← ident "lean_box"
         big := ← ident Kind.mul.bigName
         overflow := ← ident NatMulClight.overflowName
         first := ← ident "a1"
         second := ← ident "a2"
         firstValue := ← ident "n1"
         secondValue := ← ident "n2"
         product := ← ident "r"
         firstUnboxTemporary := ← ident "lean_header_temporary_first_unbox"
         secondUnboxTemporary := ← ident "lean_header_temporary_second_unbox"
         boxTemporary := ← ident "lean_header_temporary_box"
         overflowTemporary := ← ident "lean_header_temporary_overflow"
         fitsTemporary := ← ident "lean_header_temporary_fits"
         callTemporary := ← ident "lean_header_temporary_call"
         firstScalarTemporary := ← ident "lean_header_temporary_first_scalar"
         scalarsTemporary := ← ident "lean_header_temporary_scalars"
         secondScalarTemporary := ← ident "lean_header_temporary_second_scalar" }

/-- The Clight1 function of a kind in `context`, at `ToClight.pointerType context.leanObjectType`
over the identifiers of `addIdentifiersIn`, `subIdentifiersIn` or `mulIdentifiersIn`;
`lean_nat_div` and `lean_nat_mod` are `Division.function` of `Division.div` and `Division.mod`,
`lean_nat_mul` compares with `LEAN_MAX_SMALL_NAT` of LP64 (`NatMulClight.limit`), and
`lean_nat_land` and `lean_nat_lor` are `TaggedBitwise.function` of `TaggedBitwise.land` and
`TaggedBitwise.lor`, `lean_nat_lxor` is `xorFunction` and `lean_nat_shiftr` is
`shiftRightFunction` over `shiftIdentifiersIn`. -/
def Kind.functionIn (context : ToClight.Context) : Kind → ToClight.Result Clight.Function
  | .add => do
    pure (NatAddClight.clight1NatAddFunction (ToClight.pointerType context.leanObjectType)
      (← addIdentifiersIn context))
  | .sub => do
    pure (NatSubClight.clight1NatSubFunction (ToClight.pointerType context.leanObjectType)
      (← subIdentifiersIn context .sub))
  | .div => do
    pure (Division.div.function (ToClight.pointerType context.leanObjectType)
      (← subIdentifiersIn context .div))
  | .mod => do
    pure (Division.mod.function (ToClight.pointerType context.leanObjectType)
      (← subIdentifiersIn context .mod))
  | .mul => do
    pure (NatMulClight.function (ToClight.pointerType context.leanObjectType) NatMulClight.limit
      (← mulIdentifiersIn context))
  | .land => do
    pure (TaggedBitwise.land.function (ToClight.pointerType context.leanObjectType)
      (← subIdentifiersIn context .land))
  | .lor => do
    pure (TaggedBitwise.lor.function (ToClight.pointerType context.leanObjectType)
      (← subIdentifiersIn context .lor))
  | .xor => do
    pure (xorFunction (ToClight.pointerType context.leanObjectType)
      (← subIdentifiersIn context .xor))
  | .shiftRight => do
    pure (shiftRightFunction (ToClight.pointerType context.leanObjectType)
      (← shiftIdentifiersIn context))

/-- The externals that the Clight1 function of a kind calls besides its slow path: for `.mul`,
`lean_nat_overflow_mul` at `lean_object * (size_t, size_t)` (`IntArithClight.bigExternal`), and
none for the other kinds. -/
def Kind.overflowDefinitions (context : ToClight.Context) :
    Kind → ToClight.Result (List (Clight.Ident × Clight.GlobDef))
  | .mul => do
    let overflow ← UIntHeaderClight.identifierIn context NatMulClight.overflowName
    let sizes := [ScalarClight.uint64Type, ScalarClight.uint64Type]
    pure [(overflow, .function (.external
      (IntArithClight.bigExternal context NatMulClight.overflowName sizes)
      sizes (ToClight.pointerType context.leanObjectType) Clight.defaultCallingConvention))]
  | _ => pure []

/-- The definitions of `kind` in `context`: the external slow path at
`lean_object * (lean_object *, lean_object *)` (`IntArithClight.bigExternal`), then the externals
of `kind.overflowDefinitions context`, then the Clight1 function `kind.functionIn context` at the
identifier of `kind.symbol`. -/
def kindDefinitions (context : ToClight.Context) (kind : Kind) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  let pointer := ToClight.pointerType context.leanObjectType
  let symbol ← UIntHeaderClight.identifierIn context kind.symbol
  let big ← UIntHeaderClight.identifierIn context kind.bigName
  let function ← kind.functionIn context
  let overflow ← kind.overflowDefinitions context
  pure ((big, .function (.external
      (IntArithClight.bigExternal context kind.bigName [pointer, pointer])
      [pointer, pointer] pointer Clight.defaultCallingConvention)) ::
    overflow ++ [(symbol, .function (.internal function))])

/-- The definitions of the kinds `selected` in `context`: `kindDefinitions` of each, in order. -/
def definitionsIn (context : ToClight.Context) (selected : List Kind) :
    ToClight.Result (List (Clight.Ident × Clight.GlobDef)) := do
  pure (← selected.mapM (kindDefinitions context)).flatten

end CertiLean.EmitC.NatArithClight
