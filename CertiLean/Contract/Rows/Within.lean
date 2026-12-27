/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing
public import CertiLean.Contract.Rows.DivExactCalls
public import CertiLean.Contract.Rows.Nat.AbsClosing
public import CertiLean.Contract.Rows.OfNatLT
public import CertiLean.Contract.Rows.ToIntRoute
public import CertiLean.EndToEnd.Contains

/-!
# The facts on the header functions of a C file, in every program that contains it

Each function of `lean.h` that a body calls has a structure of facts on the program: distinct
definition names, the definitions that its body calls, and facts on identifiers. A program that
contains a C file (`ProgramInput.Contains`) keeps these definitions (`Kept`: each has a body or
declares a runtime function), so it has the same facts, and a check of the file serves the claims in
every such program. The theorem of each structure is its `within`, by the tactic `facts_within`.

* `Inline.CallTarget.within`, `Inline.ExternalTarget.within`: the function that a call names.
* `NatComparison.Slice.within`, `OfNat.Slice.within`, `OfBitVec.OfBitVecSlice.within`:
  comparisons and conversions; `ContractSelection.Slices.within`: all of a selection.
  `OfBitVec.MkSlice.within`: a conversion of a bit vector, over any `lean_dec` that the program
  keeps.
* `IntOfNat.Slice.within`, `NatArithRun.Slice.within`, `IntArithRun.Slice.within`,
  `NatAbs.Targets.within`: arithmetic.
* `OfNatLT.Slice.within`, `NumberExternal.ToIntSlice.within`, `DivExact.Slice.within`: the functions
  of the tables of standard externs.
-/

@[expose] public section

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `kept_kind kind` is `kept_definition` for the C function of the operation `kind`: at each operation
of the family. -/
local macro "kept_kind " kind:ident : tactic => `(tactic|
  (generalize $kind = chosen
   cases chosen <;> first
    | kept_definition
    | next operation => cases operation <;> kept_definition))

set_option hygiene false in
/-- `facts_within slice contains` proves a structure of facts on the program of which `contains` says
that it contains the program of `slice`: its names are distinct, a kept definition of the smaller
program is one of the larger (`kept_definition`, at each `kind` of an operation if the definition
depends on it, and at either form `inline` of `lean_unbox`), and a fact without a program stays. -/
local macro "facts_within " slice:ident contains:ident : tactic => `(tactic|
  (cases $slice:ident
   constructor <;> first
    | assumption
    | exact ($contains).nodup
    | exact ($contains).mem (by assumption) (by kept_definition)
    | exact ($contains).mem (by assumption) (by kept_kind kind)
    | exact Exists.imp (fun inline member =>
        ($contains).mem member (by cases inline <;> kept_definition)) (by assumption)
    | (intro condition
       exact ($contains).mem (by apply_assumption; exact condition)
        (by first | kept_definition | kept_kind kind))))

variable {larger smaller : CheckedProgram}

namespace CertiLean.Runtime.Header.Inline

/-- A call names the same function in every program that contains the file, if this function
initializes no module. -/
theorem CallTarget.within {function callee : Clight.Function} {identifier : Clight.Ident}
    (target : CallTarget smaller function identifier callee)
    (contains : larger.input.Contains smaller.input)
    (ordinary : EmitC.Program.isModuleInitializer callee = false) :
    CallTarget larger function identifier callee :=
  ⟨contains.nodup, contains.mem target.member (.internal ordinary), target.absent⟩

/-- A call names the same runtime function in every program that contains the file. -/
theorem ExternalTarget.within {function : Clight.Function} {identifier : Clight.Ident}
    {external : Clight.ExternalFunction} {parameters : List Clight.CType} {result : Clight.CType}
    {convention : Clight.CallingConvention}
    (target : ExternalTarget smaller function identifier external parameters result convention)
    (contains : larger.input.Contains smaller.input)
    (kept : EndToEnd.Kept
      (identifier, .function (.external external parameters result convention))) :
    ExternalTarget larger function identifier external parameters result convention :=
  ⟨contains.nodup, contains.mem target.member kept, target.absent⟩

end CertiLean.Runtime.Header.Inline

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- Either form of `lean_unbox` stays. -/
theorem NatComparison.UnboxMember.within {unbox : Clight.Ident}
    (member : UnboxMember smaller unbox) (contains : larger.input.Contains smaller.input) :
    UnboxMember larger unbox := by
  cases member with
  | external found => exact .external (contains.mem found (by kept_definition))
  | internal pointer found => exact .internal pointer (contains.mem found (.inl rfl))

/-- The facts of the `int` fast path. -/
theorem NatComparison.IntSlice.within {ids : EmitC.NatCompareClight.Identifiers}
    (slice : IntSlice smaller ids) (contains : larger.input.Contains smaller.input) :
    IntSlice larger ids :=
  { slice with
    scalarToIntMember := contains.mem slice.scalarToIntMember (.inl rfl)
    unboxMember := slice.unboxMember.within contains }

/-- The facts of a comparison. -/
theorem NatComparison.Slice.within {c : NatComparison} {ids : EmitC.NatCompareClight.Identifiers}
    (slice : c.Slice smaller ids) (contains : larger.input.Contains smaller.input) :
    c.Slice larger ids :=
  { slice with
    namesNodup := contains.nodup
    isScalarMember := contains.mem slice.isScalarMember (by kept_definition)
    bigMember := contains.mem slice.bigMember (by kept_kind c)
    compareMember := contains.mem slice.compareMember (.inl rfl)
    int := fun fast => (slice.int fast).within contains }

/-- The facts of `lean_uintN_of_nat`. -/
theorem OfNat.Slice.within {ids : EmitC.OfNatClight.Identifiers} (slice : Slice smaller ids)
    (contains : larger.input.Contains smaller.input) : Slice larger ids :=
  { slice with
    namesNodup := contains.nodup
    isScalarMember := contains.mem slice.isScalarMember (by kept_definition)
    unboxMember := slice.unboxMember.within contains }

/-- The facts of `lean_intN_of_nat`. -/
theorem OfNat.IntSlice.within {ids : EmitC.OfNatClight.Identifiers} (slice : IntSlice smaller ids)
    (contains : larger.input.Contains smaller.input) : IntSlice larger ids :=
  { slice with toSlice := slice.toSlice.within contains }

/-- The facts of `lean_intN_of_int`. -/
theorem OfNat.OfIntSlice.within {ids : EmitC.OfNatClight.Identifiers} {reader : Clight.Ident}
    (slice : OfIntSlice smaller ids reader) (contains : larger.input.Contains smaller.input) :
    OfIntSlice larger ids reader :=
  { slice with
    toSlice := slice.toSlice.within contains
    scalarToInt64Member := contains.mem slice.scalarToInt64Member (.inl rfl) }

/-- The facts of `lean_uintN_of_nat_mk`. -/
theorem OfBitVec.OfBitVecSlice.within {kind : Source.ScalarKind}
    {ids : EmitC.OfNatClight.Identifiers} {mk : EmitC.OfNatClight.MkIdentifiers}
    {decIds : EmitC.CtorReleaseHeaderClight.Identifiers}
    (slice : OfBitVecSlice smaller kind ids mk decIds)
    (contains : larger.input.Contains smaller.input) : OfBitVecSlice larger kind ids mk decIds :=
  { slice with
    toSlice := slice.toSlice.within contains
    ofNatMember := contains.mem slice.ofNatMember (.inl rfl)
    decMember := contains.mem slice.decMember (.inl rfl)
    decIsScalarMember := contains.mem slice.decIsScalarMember (by kept_definition) }

/-- The facts of `lean_uintN_of_nat_mk` over the function `dec`, which a program that contains the
file keeps (`kept`), such as the external `lean_dec` of the header (`externalDec`). -/
theorem OfBitVec.MkSlice.within {kind : Source.ScalarKind} {ids : EmitC.OfNatClight.Identifiers}
    {mk : EmitC.OfNatClight.MkIdentifiers} {dec : Clight.Fundef}
    (slice : MkSlice smaller kind ids mk dec) (contains : larger.input.Contains smaller.input)
    (kept : EndToEnd.Kept (mk.dec, .function dec)) : MkSlice larger kind ids mk dec :=
  { slice with
    toSlice := slice.toSlice.within contains
    ofNatMember := contains.mem slice.ofNatMember (.inl rfl)
    decMember := contains.mem slice.decMember kept }

/-- The facts of `lean_nat_to_int`. -/
theorem IntOfNat.Slice.within {ids : EmitC.NatToIntClight.Identifiers} (slice : Slice smaller ids)
    (contains : larger.input.Contains smaller.input) : Slice larger ids :=
  { slice with
    namesNodup := contains.nodup
    isScalarMember := contains.mem slice.isScalarMember (by kept_definition)
    unboxMember := slice.unboxMember.within contains
    bigMember := contains.mem slice.bigMember (by kept_definition) }

/-- The facts of `lean_int_to_nat`. -/
theorem NatAbs.Slice.within {ids : EmitC.NatAbsClight.Identifiers} (slice : Slice smaller ids)
    (contains : larger.input.Contains smaller.input) : Slice larger ids := by
  facts_within slice contains

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-- **The facts of all functions of a selection of contracts.** -/
theorem CertiLean.EndToEnd.Closing.ContractSelection.Slices.within {selection : ContractSelection}
    (slices : selection.Slices smaller) (contains : larger.input.Contains smaller.input) :
    selection.Slices larger where
  comparisons c selected := (slices.comparisons c selected).within contains
  ofNat signed kind selected := by
    have slice := slices.ofNat signed kind selected
    cases signed
    · exact Contract.OfNat.Slice.within slice contains
    · exact Contract.OfNat.IntSlice.within slice contains
  ofInt kind selected := (slices.ofInt kind selected).within contains
  ofBitVec kind selected := (slices.ofBitVec kind selected).within contains

namespace CertiLean.Tactic.Header

/-- The facts of a function of the `Nat` arithmetic. -/
theorem NatArithRun.Slice.within {kind : EmitC.NatArithClight.Kind} (slice : Slice smaller kind)
    (contains : larger.input.Contains smaller.input) : Slice larger kind := by
  facts_within slice contains

/-- The facts of a function of the `Int` arithmetic. -/
theorem IntArithRun.SliceCore.within {kind : EmitC.IntArithClight.Kind}
    (slice : SliceCore smaller kind) (contains : larger.input.Contains smaller.input) :
    SliceCore larger kind := by
  facts_within slice contains

/-- The facts of a function of the `Int` arithmetic that builds its result. -/
theorem IntArithRun.Slice.within {kind : EmitC.IntArithClight.Kind} (slice : Slice smaller kind)
    (contains : larger.input.Contains smaller.input) : Slice larger kind :=
  ⟨slice.toSliceCore.within contains, slice.builds⟩

/-- The facts of `lean_nat_abs`. -/
theorem NatAbs.Targets.within {ids : EmitC.NatAbsClight.Identifiers}
    {boxIds : EmitC.InitializationHeaderClight.Identifiers}
    {compareIds : EmitC.NatCompareClight.Identifiers}
    (targets : Targets smaller ids boxIds compareIds)
    (contains : larger.input.Contains smaller.input) : Targets larger ids boxIds compareIds where
  slice := targets.slice.within contains
  bigTarget := targets.bigTarget.within contains (by kept_definition)
  boxTarget := targets.boxTarget.within contains rfl
  compareSlice := targets.compareSlice.within contains
  lessTarget := targets.lessTarget.within contains rfl
  incTarget := targets.incTarget.within contains (by kept_definition)
  negSlice := targets.negSlice.within contains
  negTarget := targets.negTarget.within contains rfl
  toNatTarget := targets.toNatTarget.within contains rfl

/-- The facts of a conversion of a natural number within the bound of its word. -/
theorem OfNatLT.Slice.within {kind : Source.ScalarKind} {ids : EmitC.OfNatClight.Identifiers}
    (slice : Slice smaller kind ids) (contains : larger.input.Contains smaller.input) :
    Slice larger kind ids := by
  facts_within slice contains

/-- The facts of a conversion of a signed word to an integer. -/
theorem NumberExternal.ToIntSlice.within {kind : Source.ScalarKind} (slice : ToIntSlice smaller kind)
    (contains : larger.input.Contains smaller.input) : ToIntSlice larger kind :=
  ⟨slice.convert.within contains rfl, slice.box.within contains rfl,
    slice.big.within contains (by kept_definition)⟩

/-- The facts of `lean_nat_div_exact`. -/
theorem NatDivExact.Slice.within (slice : Slice smaller)
    (contains : larger.input.Contains smaller.input) : Slice larger := by
  facts_within slice contains

/-- The facts of `lean_int_div_exact`. -/
theorem IntDivExact.Slice.within (slice : Slice smaller)
    (contains : larger.input.Contains smaller.input) : Slice larger := by
  facts_within slice contains

/-- The facts of either exact quotient. -/
theorem DivExact.Slice.within {op : Source.Model.ExactOp} (slice : Slice smaller op)
    (contains : larger.input.Contains smaller.input) : Slice larger op := by
  cases op
  · exact NatDivExact.Slice.within slice contains
  · exact IntDivExact.Slice.within slice contains

end CertiLean.Tactic.Header
