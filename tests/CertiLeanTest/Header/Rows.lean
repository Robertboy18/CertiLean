/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.UIntDefinitions
import CertiLean.Simulation.Concrete.Call.Header
import CertiLean.Simulation.Concrete.Call.ExternLink
import CertiLean.Simulation.Concrete.Call.Let
import CertiLean.Simulation.Concrete.UnsignedToNat
import CertiLean.Contract.Rows.Table
import CertiLean.ToClight.SelectionBytes

/-!
# Tests for the source rows of the header table

`Source.rowTable` against the header rows: every source row has the function and the symbol of a
header row (`@[header_row]`) or of a total correctness row (`@[header_total]`, the arithmetic of floats), or
its function is opaque in Lean (`Float.toFloat32` and `Float32.toFloat`), and, for every source row
of the function `name` and the symbol `symbol`, the theorems `(Source.rowOf? name).map Source.Row.symbol = some symbol` and
`∀ ident, headerFunctions ident name = UIntHeaderClight.function? symbol ident` are added to the
environment (so checked by the kernel). `CertiLeanTest.Header.Definitions` checks that
`UIntHeaderClight.function?` of the symbol of a header row is the function of the `Computes`
statement of the row. The header rows on unboxed scalars without a source row are listed (none:
the rows of `USize`, of `UInt64.toUSize` and of the comparisons of `ISize` are source rows for
64-bit targets only). The negative tests: the kernel rejects the second theorem for `UInt8.add` with
the symbol `lean_uint8_sub`, and for `Float.add` with the symbols `lean_float_sub` and
`lean_float32_add`. The exact statements of the retired per-row contracts of `Source.Model`
(`uint8DecEq_contract` ... `uint32DecLt_contract`) are proved by the row step
`Source.Model.Prim.row rfl`.

The `to_nat` calls (a `Nat` result is an object, so no source row of `Source.rowTable`, whose
results are unboxed scalars, holds them): at the program of a certificate and its literal header,
`Clight1Literal.clightCallRun_tagged` at the kind `usize` with `usizeToNat_computes` gives the
`ClightCallRun` of `lean_usize_to_nat` on `.scalar (.usize n)` with the result `.tagged n.toNat`
when `n.toNat < 2 ^ 63` (a word of `2 ^ 63` or more has no source step), at the kind `uint32` with
`literalUnsignedToNat_computes` the one of the header's `lean_unsigned_to_nat`, and at the kinds
`uint8`, `uint16` and `uint32` with `uintToNat_computes_word` the one of the table bodies of
`lean_uint8_to_nat`, `lean_uint16_to_nat` and `lean_uint32_to_nat`
(`UIntHeaderClight.toNatFunction` at `.i8`, `.i16`, `.i32` and the LP64 naming) on
`.scalar (.uint8 a)`, … with the result `.tagged a.toNat`, for every word; their `lean_object*`
result type and the refinement of their calls at every runtime interface
(`Clight1Literal.callsRefine_uintToNat` over `Clight1Literal.uintToNatFunctions`). The
`lean_usize_to_nat` entry of the source model: the step
`Source.Model.Prim.usizeToNat` of `USize.toNat` (and, by `Prim.cAlias`, of `USize.toBitVec`, the
other constant with that C function) on a word below `2 ^ 63`; the `lean_object*` result type of
both (`CallResultType.externType?`, `CallResultType.natObjectNames`); and the refinement of their
calls over the header's `lean_usize_to_nat` at every runtime interface
(`Clight1Literal.callsRefine_usizeToNat` over `Clight1Literal.usizeToNatFunctions`, the closed
lookup that is the function of every literal header, `Clight1Literal.usizeToNatFunctions_eq`).
The same for `UInt64.toNat` and `UInt64.toBitVec` over the body of `lean_uint64_to_nat`
(`Clight1Literal.callsRefine_uint64ToNat` over `Clight1Literal.uint64ToNatFunctions`,
`Clight1Literal.uint64ToNatFunctions_eq`), with the module without declarations as an instance of
its premise `undeclared`, the `lean_object*` result type of both (`CallResultType.natObjectNames`),
and a `UInt64.toNat` link as a `Header.ExternLink`.
-/

namespace CertiLeanTest.Header.Rows

open Lean Meta
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime.Header
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Header

/-- The statement `(Source.rowOf? name).map Source.Row.symbol = some symbol`. -/
def symbolStatement (name : Name) (symbol : String) : MetaM Expr := do
  let found := mkApp (mkConst ``CertiLean.Source.rowOf?) (toExpr name)
  let symbols ← mkAppM ``Option.map #[mkConst ``CertiLean.Source.Row.symbol, found]
  mkEq symbols (← mkAppM ``Option.some #[toExpr symbol])

/-- `run` at a naming `ident : String → Clight.Ident` of the C names. -/
def withNaming {α : Type} (run : Expr → MetaM α) : MetaM α := do
  withLocalDeclD `ident (← mkArrow (mkConst ``String) (mkConst ``Clight.Ident)) run

/-- The statement `headerFunctions ident name = UIntHeaderClight.function? symbol ident`. -/
def bodyStatementAt (ident : Expr) (name : Name) (symbol : String) : MetaM Expr :=
  mkEq (mkAppN (mkConst ``headerFunctions) #[ident, toExpr name])
    (mkAppN (mkConst ``UIntHeaderClight.function?) #[toExpr symbol, ident])

/-- The statement `∀ ident, headerFunctions ident name = UIntHeaderClight.function? symbol ident`
over the namings `ident : String → Clight.Ident` of the C names. -/
def bodyStatement (name : Name) (symbol : String) : MetaM Expr :=
  withNaming fun ident => do mkForallFVars #[ident] (← bodyStatementAt ident name symbol)

/-- The theorem `name` of the statement `type`, an equation under binders, proved by `rfl`. -/
def reflTheorem (name : Name) (type : Expr) : MetaM Declaration := do
  let value ← forallTelescope type fun xs equation => do
    let some (_, left, _) := equation.eq? | throwError "not an equation"
    mkLambdaFVars xs (← mkEqRefl left)
  return .thmDecl { name, levelParams := [], type, value }

/-- Adds the theorems `equations` for all values of `variables`, each by `rfl`. The kernel checks them in one
theorem `pack`, their conjunction, so they share what it has evaluated of the tables. -/
def addPack (pack : Name) (variables : Array Expr) (equations : Array (Name × Expr)) : MetaM Unit := do
  let add (name : Name) (type value : Expr) : MetaM Unit := do
    addDecl <| .thmDecl { name, levelParams := [], type := ← mkForallFVars variables type,
                          value := ← mkLambdaFVars variables value }
  let proofs ← equations.mapM fun (_, equation) => do
    let some (_, left, _) := equation.eq? | throwError "not an equation"
    return (equation, ← mkEqRefl left)
  let (type, value) := proofs.pop.foldr (init := proofs.back!) fun (left, proof) (right, rest) =>
    (mkAnd left right, mkApp4 (mkConst ``And.intro) left right proof rest)
  add pack type value
  let mut rest := mkAppN (mkConst pack) variables
  for (name, equation) in equations.pop do
    add name equation (.proj ``And 0 rest)
    rest := .proj ``And 1 rest
  add equations.back!.1 equations.back!.2 rest

/-- The header rows on unboxed integers, `Bool`s and floats. -/
def scalarRows : MetaM (Array Row) :=
  return (← headerRows).filter fun row =>
    ["lean_uint", "lean_usize", "lean_int", "lean_isize", "lean_bool", "lean_float"].any
      (row.symbol.startsWith ·)

/--
info: 268 source rows, the symbol and the table body of each checked by the kernel
256 of the function and the symbol of a header row, 10 of a level-(3) row, and of the opaque
functions Float.toFloat32, Float32.toFloat
0 header rows on unboxed scalars without a source row
-/
#guard_msgs (whitespace := lax) in
run_meta do
  let rows ← scalarRows
  let mut (stated, total, opaques) := (0, 0, #[])
  for row in CertiLean.Source.rowTable do
    if rows.any fun header => header.function == row.name && header.symbol == row.symbol then
      stated := stated + 1
    else if (← headerTotalTheorem? row.name row.symbol).isSome then
      total := total + 1
    else
      unless (← getConstInfo row.name) matches .opaqueInfo _ do
        throwError "{row.name} ({row.symbol}) has no header row"
      opaques := opaques.push row.name
  let table := CertiLean.Source.rowTable.toArray
  for i in [0:table.size:16] do
    let pack := `CertiLeanTest.Header.Rows.pack |>.appendIndexAfter (i / 16 + 1)
    let equations (kind : Name) (statement : Name → String → MetaM Expr) :=
      (table.extract i (i + 16)).mapM fun row => return (`CertiLeanTest.Header.Rows ++ row.name ++ kind,
        ← statement row.name row.symbol)
    addPack (pack ++ `symbols) #[] (← equations `symbol symbolStatement)
    withNaming fun ident => do
      addPack (pack ++ `bodies) #[ident] (← equations `body (bodyStatementAt ident))
  IO.println s!"{CertiLean.Source.rowTable.length} source rows, the symbol and the table body of \
    each checked by the kernel"
  IO.println s!"{stated} of the function and the symbol of a header row, {total} of a level-(3) \
    row, and of the opaque functions {", ".intercalate (opaques.toList.map toString)}"
  let missing := rows.filter fun header =>
    !CertiLean.Source.rowTable.any (·.name == header.function)
  let symbols := (missing.map (·.symbol)).qsort (· < ·)
  IO.println s!"{missing.size} header rows on unboxed scalars without a source row\
    {if symbols.isEmpty then "" else ": " ++ ", ".intercalate symbols.toList}"

/--
info: rejected
rejected
rejected
-/
#guard_msgs in
run_meta do
  for (name, symbol) in [(``UInt8.add, "lean_uint8_sub"), (``Float.add, "lean_float_sub"),
      (``Float.add, "lean_float32_add")] do
    let declaration ← reflTheorem `CertiLeanTest.Header.Rows.wrongBody (← bodyStatement name symbol)
    match Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) declaration with
    | .ok _ => IO.println "accepted"
    | .error _ => IO.println "rejected"

-- A pack is rejected when one of its rows is wrong, whichever that is.
/--
info: accepted
rejected
rejected
-/
#guard_msgs in
run_meta withOptions (Elab.async.set · false) do
  for symbols in [["lean_uint8_add", "lean_uint8_sub"], ["lean_uint8_sub", "lean_uint8_sub"],
      ["lean_uint8_add", "lean_uint8_add"]] do
    let equations ← ([``UInt8.add, ``UInt8.sub].zip symbols).toArray.mapM fun (name, symbol) =>
      return (`CertiLeanTest.Header.Rows.trial ++ name, ← symbolStatement name symbol)
    let before ← getEnv
    try
      addPack `CertiLeanTest.Header.Rows.trial #[] equations
      IO.println "accepted"
    catch _ => IO.println "rejected"
    setEnv before

/-- `UInt8.decEq` has the source row of `lean_uint8_dec_eq`. -/
example : (CertiLean.Source.rowOf? ``UInt8.decEq).map (·.symbol) = some "lean_uint8_dec_eq" := rfl

/-- `USize.add` has the source row of `lean_usize_add`, which evaluates to `none` unless
`System.Platform.numBits = 64` (a family of rows for 64-bit targets only). -/
example : (CertiLean.Source.rowOf? ``USize.add).map (·.symbol) = some "lean_usize_add" := rfl

/-- `Nat.add` has no table body. -/
example (ident : String → Clight.Ident) : headerFunctions ident ``Nat.add = none := rfl

/-! The retired per-row contracts of `Source.Model` (`uint8DecEq_contract`, `uint32Add_contract`,
`uint32Mul_contract`, `uint32DecEq_contract`, `uint32DecLt_contract`), each its exact old statement
proved by the row step `Prim.row rfl`. -/

section Contracts

open CertiLean.Source.Model

/-- `UInt8.decEq` on unboxed scalars returns `boolVal (decide (a = b))`. -/
example (s : CertiLean.Runtime.State) (a b : UInt8) :
    prim ``UInt8.decEq [.scalar (.uint8 a), .scalar (.uint8 b)] s s
      (boolVal (decide (a = b))) := Prim.row rfl

/-- `UInt32.add` on unboxed scalars returns the wrapped sum. -/
example (s : CertiLean.Runtime.State) (a b : UInt32) :
    prim ``UInt32.add [.scalar (.uint32 a), .scalar (.uint32 b)] s s (.scalar (.uint32 (a + b))) :=
  Prim.row rfl

/-- `UInt32.mul` on unboxed scalars returns the wrapped product. -/
example (s : CertiLean.Runtime.State) (a b : UInt32) :
    prim ``UInt32.mul [.scalar (.uint32 a), .scalar (.uint32 b)] s s (.scalar (.uint32 (a * b))) :=
  Prim.row rfl

/-- `UInt32.decEq` on unboxed scalars returns `boolVal (decide (a = b))`. -/
example (s : CertiLean.Runtime.State) (a b : UInt32) :
    prim ``UInt32.decEq [.scalar (.uint32 a), .scalar (.uint32 b)] s s
      (boolVal (decide (a = b))) := Prim.row rfl

/-- `UInt32.decLt` on unboxed scalars returns `boolVal (decide (a < b))`. -/
example (s : CertiLean.Runtime.State) (a b : UInt32) :
    prim ``UInt32.decLt [.scalar (.uint32 a), .scalar (.uint32 b)] s s
      (boolVal (decide (a < b))) := Prim.row rfl

/-- `Float.add` on two `double`s given by their bits returns CompCert's sum of the bits. -/
example (s : CertiLean.Runtime.State) (a b : UInt64) :
    prim ``Float.add [.scalar (.floatBits a), .scalar (.floatBits b)] s s
      (.scalar (.floatBits (CertiLean.CompCert.V318.Concrete.FloatFormat.add a b))) :=
  Prim.row rfl

/-- `Float32.decLt` returns the decision on the floats that `Float32.ofBits` reads from the bits. -/
example (s : CertiLean.Runtime.State) (a b : UInt32) :
    prim ``Float32.decLt [.scalar (.float32Bits a), .scalar (.float32Bits b)] s s
      (boolVal (decide (Float32.ofBits a < Float32.ofBits b))) := Prim.row rfl

/-- A `double` is no argument of a function on `float`. -/
example (a b : UInt64) :
    rowCall? ``Float32.add [.scalar (.floatBits a), .scalar (.floatBits b)] = none := rfl

end Contracts

section ToNat

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  (certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main)
  (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
  (header : Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
  (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
  (state : CertiLean.Runtime.State)

/-- `USize.toNat n` for `n.toNat < 2 ^ 63`: the call of `lean_usize_to_nat` is a `ClightCallRun`
with the result `.tagged n.toNat`. -/
example (n : UInt64) (small : n.toNat < 2 ^ 63) :
    ClightCallRun program runtime projectionIds
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds header.literalIds)
      (fun _ => True) [.scalar (.usize n)] state state (.tagged n.toNat) :=
  Clight1Literal.clightCallRun_tagged (kind := .usize) small
    (Clight1Literal.usizeToNat_computes certified program checkedProgramInput header runtime small)
    trivial

/-- The `UInt64` instance of the small branch: the body of `lean_uint64_to_nat` of the lowered
file, the form of `lean_usize_to_nat` with the temporaries of `lean_uint64_to_nat` and its large
branch calling `lean_big_uint64_to_nat` (`Clight1Literal.uint64ToNatIds`), computes `lean_box(n)` on
every word `n` below `2 ^ 63`, at every runtime interface, so the call of `UInt64.toNat n` on it is
a `ClightCallRun` with the result `.tagged n.toNat`, the step `Prim.uint64ToNat`. -/
example (n : UInt64) (small : n.toNat < 2 ^ 63) :
    ClightCallRun program runtime projectionIds
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds (Clight1Literal.uint64ToNatIds header.literalIds))
      (fun _ => True) [.scalar (.uint64 n)] state state (.tagged n.toNat) :=
  Clight1Literal.clightCallRun_tagged (kind := .uint64) small
    (Clight1Literal.uint64ToNat_computes header certified program checkedProgramInput runtime small)
    trivial

/-- The `UInt64` instance at the largest word of the domain, `2 ^ 63 - 1`, as a literal. -/
example :
    CertiLean.Runtime.Header.Inline.Computes program runtime
      (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds (Clight1Literal.uint64ToNatIds header.literalIds))
      [.long 9223372036854775807] (.long (taggedWord (9223372036854775807 : UInt64).toNat)) :=
  Clight1Literal.uint64ToNat_computes header certified program checkedProgramInput runtime
    (by decide)

/-- The `lean_usize_to_nat` instance of `Clight1Literal.wideToNatFunction`, at the header's
`lean_big_usize_to_nat`, computes `lean_box(n)` on the largest word of the domain. -/
example :
    CertiLean.Runtime.Header.Inline.Computes program runtime
      (Clight1Literal.wideToNatFunction header.initializationIds header.literalIds
        header.literalIds.bigUSizeToNat)
      [.long 9223372036854775807] (.long (taggedWord (9223372036854775807 : UInt64).toNat)) :=
  Clight1Literal.wideToNat_computes certified program checkedProgramInput header runtime _
    (by decide)

/-- `USize.toNat` of every word of `2 ^ 63` or more has no source step: every claim over source
runs is silent about such a call (the large branch of `lean_usize_to_nat`). -/
example {n : UInt64} (big : 2 ^ 63 ≤ n.toNat) {s s' : CertiLean.Runtime.State}
    {r : CertiLean.Runtime.Value} :
    ¬CertiLean.Source.Model.Prim ``USize.toNat [.scalar (.usize n)] s s' r := by
  intro step
  obtain ⟨m, small, same, -, -⟩ := CertiLean.Source.Model.Prim.usizeToNat_inv step
  injection same with head
  injection head with scalar
  injection scalar with word
  subst word
  change n.toNat < 2 ^ 63 at small
  omega

/-- `UInt32.toNat v` for every `v`, at the header's `lean_unsigned_to_nat`: its call is a
`ClightCallRun` with the result `.tagged v.toNat`. -/
example (v : UInt32) :
    ClightCallRun program runtime projectionIds
      (Clight1.LiteralHeader.unsignedToNatFunction LP64ClightContext.context header.literalIds)
      (fun _ => True) [.scalar (.uint32 v)] state state (.tagged v.toNat) :=
  Clight1Literal.clightCallRun_tagged (kind := .uint32)
    (by have : v.toNat < 2 ^ 32 := v.toNat_lt_size; change v.toNat < 2 ^ 63; omega)
    (Clight1Literal.literalUnsignedToNat_computes certified program checkedProgramInput header
      runtime v)
    trivial

/-- `UInt8.toNat a` for every `a`: the call of the table body of `lean_uint8_to_nat` at the LP64
naming is a `ClightCallRun` with the result `.tagged a.toNat`. -/
example (a : UInt8) :
    ClightCallRun program runtime projectionIds
      (UIntHeaderClight.toNatFunction .i8 LP64ClightContext.sourceIdentifier)
      (fun _ => True) [.scalar (.uint8 a)] state state (.tagged a.toNat) :=
  have word := Clight1Literal.uintToNat_computes_word certified program checkedProgramInput header
    runtime LP64ClightContext.sourceIdentifier_injective
    (Clight1Literal.sourceIdentifier_usizeToNat header) rfl (kind := .uint8) rfl a
  Clight1Literal.clightCallRun_tagged (kind := .uint8) word.2 word.1 trivial

/-- `UInt16.toNat b` for every `b`: the call of the table body of `lean_uint16_to_nat` at the LP64
naming is a `ClightCallRun` with the result `.tagged b.toNat`. -/
example (b : UInt16) :
    ClightCallRun program runtime projectionIds
      (UIntHeaderClight.toNatFunction .i16 LP64ClightContext.sourceIdentifier)
      (fun _ => True) [.scalar (.uint16 b)] state state (.tagged b.toNat) :=
  have word := Clight1Literal.uintToNat_computes_word certified program checkedProgramInput header
    runtime LP64ClightContext.sourceIdentifier_injective
    (Clight1Literal.sourceIdentifier_usizeToNat header) rfl (kind := .uint16) rfl b
  Clight1Literal.clightCallRun_tagged (kind := .uint16) word.2 word.1 trivial

/-- `UInt32.toNat v` for every `v`: the call of the table body of `lean_uint32_to_nat` at the LP64
naming is a `ClightCallRun` with the result `.tagged v.toNat`. -/
example (v : UInt32) :
    ClightCallRun program runtime projectionIds
      (UIntHeaderClight.toNatFunction .i32 LP64ClightContext.sourceIdentifier)
      (fun _ => True) [.scalar (.uint32 v)] state state (.tagged v.toNat) :=
  have word := Clight1Literal.uintToNat_computes_word certified program checkedProgramInput header
    runtime LP64ClightContext.sourceIdentifier_injective
    (Clight1Literal.sourceIdentifier_usizeToNat header) rfl (kind := .uint32) rfl v
  Clight1Literal.clightCallRun_tagged (kind := .uint32) word.2 word.1 trivial

/-- The calls of `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat` and their aliases `toBitVec` have
the result type `lean_object*`. -/
example :
    CallResultType.externType? ``UInt8.toNat = some .leanObjectPointer ∧
      CallResultType.externType? ``UInt16.toBitVec = some .leanObjectPointer ∧
      CallResultType.externType? ``UInt32.toNat = some .leanObjectPointer := by
  refine ⟨?_, ?_, ?_⟩ <;> exact CallResultType.externType?_of_natObjectNames (by kernel_rfl)
    (by decide +kernel) (by decide +kernel)

/-- The calls of `UInt8.toNat`, `UInt16.toNat`, `UInt32.toNat` and their aliases of every module
that declares none refine over the table bodies at the LP64 naming, at every runtime interface,
for every word. -/
example {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared :
      ∀ d ∈ P, CertiLean.Source.canonical d.name ∉ CertiLean.Source.Model.narrowToNatNames) :
    CallsRefine program runtime projectionIds P
      (Clight1Literal.uintToNatFunctions LP64ClightContext.sourceIdentifier)
      CertiLean.Source.Model.prim :=
  Clight1Literal.callsRefine_uintToNat certified program checkedProgramInput header runtime
    projectionIds LP64ClightContext.sourceIdentifier_injective
    (Clight1Literal.sourceIdentifier_usizeToNat header) rfl undeclared

/-- `USize.toBitVec` has the C function of `USize.toNat` (`lean_usize_to_nat`), so its source step
on a word below `2 ^ 63` is the step of `USize.toNat`: the state kept and the tagged `Nat` of the
word. -/
example (n : UInt64) (small : n.toNat < 2 ^ 63) :
    CertiLean.Source.Model.Prim ``USize.toBitVec [.scalar (.usize n)] state state
      (.tagged n.toNat) :=
  .cAlias (by decide) (by decide) (.usizeToNat small)

/-- The calls of `USize.toNat` and `USize.toBitVec` have the result type `lean_object*`. -/
example :
    CallResultType.externType? ``USize.toNat = some .leanObjectPointer ∧
      CallResultType.externType? ``USize.toBitVec = some .leanObjectPointer := by
  refine ⟨?_, ?_⟩ <;> exact CallResultType.externType?_of_natObjectNames (by kernel_rfl)
    (by decide +kernel) (by decide +kernel)

/-- The lookup of `lean_usize_to_nat` is closed: the kernel evaluates it at `USize.toBitVec` to a
function and at `UInt64.toNat`, whose C function is `lean_uint64_to_nat`, to none. -/
example :
    (Clight1Literal.usizeToNatFunctions ``USize.toBitVec).isSome ∧
      Clight1Literal.usizeToNatFunctions ``UInt64.toNat = none := by
  decide +kernel

/-- The function of the lookup at `USize.toNat` is the `lean_usize_to_nat` of every literal
header. -/
example :
    Clight1Literal.usizeToNatFunctions ``USize.toNat =
      some (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
        header.initializationIds header.literalIds) :=
  Clight1Literal.usizeToNatFunctions_eq header rfl

/-- The calls of `USize.toNat` and `USize.toBitVec` of every module that declares neither refine
over the header's `lean_usize_to_nat`, at every runtime interface. -/
example {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, CertiLean.Source.canonical d.name ≠ ``USize.toNat) :
    CallsRefine program runtime projectionIds P Clight1Literal.usizeToNatFunctions
      CertiLean.Source.Model.prim :=
  Clight1Literal.callsRefine_usizeToNat certified program checkedProgramInput header runtime
    projectionIds undeclared

/-- The calls of `UInt64.toNat` and `UInt64.toBitVec` have the result type `lean_object*`. -/
example :
    CallResultType.externType? ``UInt64.toNat = some .leanObjectPointer ∧
      CallResultType.externType? ``UInt64.toBitVec = some .leanObjectPointer := by
  refine ⟨?_, ?_⟩ <;> exact CallResultType.externType?_of_natObjectNames (by kernel_rfl)
    (by decide +kernel) (by decide +kernel)

/-- The lookup of `lean_uint64_to_nat` is closed: the kernel evaluates it at `UInt64.toBitVec`,
whose C function is `lean_uint64_to_nat`, to a function and at `USize.toNat` to none. -/
example :
    (Clight1Literal.uint64ToNatFunctions ``UInt64.toBitVec).isSome ∧
      Clight1Literal.uint64ToNatFunctions ``USize.toNat = none := by
  decide +kernel

/-- The function of the lookup at `UInt64.toNat` is the table body of `lean_uint64_to_nat`
(`UIntHeaderClight.uint64ToNatFunction`) at the LP64 naming, the function that the lowered file
defines, and it is the body of `lean_usize_to_nat` over the identifiers of every literal header
with the temporaries of `lean_uint64_to_nat` and its large branch calling
`lean_big_uint64_to_nat`. -/
example :
    Clight1Literal.uint64ToNatFunctions ``UInt64.toNat =
        some (UIntHeaderClight.uint64ToNatFunction LP64ClightContext.sourceIdentifier) ∧
      Clight1Literal.uint64ToNatFunctions ``UInt64.toNat =
        some (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
          header.initializationIds (Clight1Literal.uint64ToNatIds header.literalIds)) :=
  ⟨rfl, Clight1Literal.uint64ToNatFunctions_eq header rfl⟩

/-- The premise `undeclared` of `Clight1Literal.callsRefine_uint64ToNat` holds of the module with
no declarations, and of every module that declares neither `UInt64.toNat` nor `UInt64.toBitVec`
the calls of both refine over the body of `lean_uint64_to_nat`, at every runtime interface. -/
example :
    CallsRefine program runtime projectionIds [] Clight1Literal.uint64ToNatFunctions
      CertiLean.Source.Model.prim :=
  Clight1Literal.callsRefine_uint64ToNat header certified program checkedProgramInput runtime
    projectionIds (fun _ member => nomatch member)

/-- A `UInt64.toNat` link is an `ExternLink`, the right case of its last disjunction: the lookup
`Clight1Literal.uint64ToNatFunctions` at `UInt64.toNat`, which the kernel evaluates. -/
example :
    ∃ function, Header.ExternLink ``UInt64.toNat function :=
  match h : Clight1Literal.uint64ToNatFunctions ``UInt64.toNat with
  | some function => ⟨function, .inr (.inr (.inr h))⟩
  | none => absurd h (by decide +kernel)

end ToNat

/--
info: 'CertiLeanTest.Header.Rows.UInt32.add.body' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CertiLeanTest.Header.Rows.UInt32.add.body

end CertiLeanTest.Header.Rows
