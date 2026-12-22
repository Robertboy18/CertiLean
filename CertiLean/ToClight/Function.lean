/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.PositiveNumber
import CertiLean.EmitC.NumberTrie
import CertiLean.Runtime.Header.Inline.DecDefinitions
import CertiLean.Runtime.Header.Inline.Int64SintDefinitions
import CertiLean.Runtime.Header.OnceClight1
import CertiLean.ToClight.Declaration
import CertiLean.ToClight.FunctionBody
import CertiLean.ToClight.SelectionBytes
import CertiLean.Tactic.LoweringCases

/-!
# Lowering of functions and translation units

The top level of the Surface-C to Clight lowering. `addParameter` (`ToClight.Parameters`)
lowers a named parameter into a local binding, with the lemmas on the parameter list that
`lowerFunction` uses. `lowerFunction` produces a `LoweredFunction` with its string table and string globals,
`lowerFunctionDeclaration` the declared function (the prior internal body for an inherited header
prototype), and `lowerGlobalDefinition` a global.

`lowerItems` lowers the items of a translation unit into a `LoweredTranslationUnit`, and
`lowerTranslationUnit` adds the header definitions and reverses the public names. The membership
evidence `LoweredFunctionDefinitionMember`, `LoweredFunctionDeclarationMember` and
`LoweredGlobalDefinitionMember`, with theorems such as `lowerItems_functionDefinition_mem`
(which also relates the occurrence's output string table to the final one) and
`lowerTranslationUnit_globalDefinition_mem`,
shows that every function definition, unshadowed function declaration and global
definition appears as its exact Clight definition. `lowerTranslationUnit` shadows the
prototypes of the unit's own function definitions, of `headerFunctionNames`, the
functions `lean.h` defines `static inline` that every header build defines as internal
functions, of `headerBodies`, the table functions whose bodies it adds, and of the `Nat`
comparison functions it adds for `natCompareBodies` (`definedFunctionNames`), and lowers a
declaration that a later item repeats once (`redeclares`); `Program.assemble` rejects a program in which a call of such a function
names no definition of the selected header.
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.EmitC

open CertiLean.CompCert.V318

/-- Lower a Surface-C global definition to its identifier and a Clight global variable. Without an initializer the data
is empty for `external` linkage and a `.space` of the type's size otherwise; with one it is `context.globalInitializer`.
-/
def lowerGlobalDefinition (context : Context)
    (definition : Surface.GlobalDefinition) :
    Result (Clight.Ident × Clight.GlobDef) := do
  let some identifier := context.identifier definition.name
    | throw (.missingIdentifier definition.name)
  let type ← ofType context definition.type
  let initializers ←
    match definition.initializer with
    | none =>
        if definition.linkage = .external then
          pure []
        else
          let some size := context.sizeOf type
            | throw (.missingObjectSize definition.name)
          pure [.space size]
    | some _ =>
        let some data := context.globalInitializer definition
          | throw (.missingGlobalInitializer definition.name)
        pure data
  pure (identifier,
    .variable {
      info := type
      initializers := initializers
      readonly := definition.const
      volatile := false
    })

/-- Neither a static definition nor a redeclaration inheriting its linkage is public. -/
def linkageIsPublic : Surface.Linkage → Bool
  | .internal | .fromHeader _ => false
  | .plain
  | .exported
  | .external => true

/-- The names of the function definitions of `items`, in order. -/
def functionDefinitionNames :
    List Surface.ExternalItem → List String
  | [] => []
  | .functionDefinition definition :: items =>
      definition.name :: functionDefinitionNames items
  | _ :: items =>
      functionDefinitionNames items

/--
The functions that the pinned Lean 4.37.0 `lean.h` defines `static inline`, that EmitC can emit a
prototype of, and that every header build defines as internal functions: `lean_usize_to_nat`
(`lean.h` line 1708), whose prototype `lean_object* lean_usize_to_nat(size_t);` EmitC emits for
`@[extern "lean_usize_to_nat"] USize.toNat`. `Clight1.RuntimeHeader.build`,
`RuntimeHeaderClight.build`, `GeneratedMain.InlineRuntimeHeaderClight.build`,
`GeneratedMain.DataRuntimeHeaderClight.build` and `GeneratedMain.DataSetterRuntimeHeaderClight.build`
define it.

The other `static inline` functions of `lean.h` are not listed. Among them, those of the table
`EmitC.UIntHeaderClight.definitions`, such as `lean_uint8_dec_eq` (`lean.h` line 2276), and the
`dec` wrappers of the `Nat` comparisons, such as `lean_nat_dec_eq` (`lean.h` line 1817), are
defined by the lowered unit that declares them (`headerBodies`, `natCompareBodies`),
`lean_obj_once` (`lean.h` lines 3821-3826) by the lowered unit that defines a once cell, and the
scalar once reads `lean_uint8_once` to `lean_float_once` (lines 3828-3889) by the lowered unit
that defines the slot of a closed term of their type (`onceDefinitions`).
`Program.assemble` rejects a program in which a direct call of a lowered function to a function
of this list names no definition (`Program.unresolvedHeaderCallees`,
`Program.assemble_exists_callee_mem`), so a unit that calls one of them assembles only
with a header that defines it.
-/
def headerFunctionNames : List String :=
  ["lean_usize_to_nat"]

/-- The names of the function declarations (prototypes) of `items`. -/
def functionDeclarationNames :
    List Surface.ExternalItem → List String
  | [] => []
  | .functionDeclaration declaration :: items =>
      declaration.name :: functionDeclarationNames items
  | _ :: items =>
      functionDeclarationNames items

/--
The functions of `EmitC.UIntHeaderClight.definitions` (the integer and `Bool` functions that
`lean.h` defines `static inline`) whose bodies `lowerTranslationUnit` adds to the definitions of
`items`: those that `items` declares, does not define, and that `headerFunctionNames` does not
list. EmitC emits a prototype for each extern function a module uses, so these are the table
functions that `items` can call.
-/
def headerBodies (items : List Surface.ExternalItem) : List EmitC.UIntHeaderClight.Definition :=
  Utf8.selectByBytes headerSymbolBytes EmitC.UIntHeaderClight.definitions
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- `headerBodies` is the filter of `EmitC.UIntHeaderClight.definitions` by the names that `items` declares, does
not define, and that `headerFunctionNames` does not list (`headerSymbolBytes_eq`, `Utf8.selectByBytes_map`). -/
theorem headerBodies_eq (items : List Surface.ExternalItem) :
    headerBodies items =
      EmitC.UIntHeaderClight.definitions.filter fun definition =>
        (functionDeclarationNames items).contains definition.symbol &&
          !(functionDefinitionNames items ++ headerFunctionNames).contains definition.symbol := by
  rw [headerBodies, headerSymbolBytes_eq]
  exact Utf8.selectByBytes_map (fun definition : EmitC.UIntHeaderClight.Definition => definition.symbol) _ _ _

/-- The strict Boolean operators (`lean_strict_or`, `lean_strict_and`) that the unit declares but
does not define. -/
def strictBodies (items : List Surface.ExternalItem) : List EmitC.UIntHeaderClight.Definition :=
  Utf8.selectByBytes
    (utf8_bytes_of% (EmitC.UIntHeaderClight.strictDefinitions.map (·.symbol)))
    EmitC.UIntHeaderClight.strictDefinitions ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- The header table bodies of the unit: `headerBodies`, the integer and conversion table used by
`headerBodies_eq`, then the strict Boolean operators of `strictBodies`. -/
def scalarBodies (items : List Surface.ExternalItem) : List EmitC.UIntHeaderClight.Definition :=
  headerBodies items ++ strictBodies items

/-- Whether `lowerTranslationUnit` adds `lean_nat_abs` (`lean.h` lines 2213-2220, which `lean.h`
defines `static inline`; the C function of `Int.natAbs`), the `lean_int_to_nat` that it calls
(lines 2204-2211, also `static inline`) and the external `lean_big_int_to_nat` (line 2203) that
`lean_int_to_nat` calls to the definitions of `items`: whether `items` declares `lean_nat_abs`,
does not define it, and `headerFunctionNames` does not list it. -/
def natAbsSelected (items : List Surface.ExternalItem) : Bool :=
  @List.contains _ (@List.instBEq _ instBEqOfDecidableEq) ((functionDeclarationNames items).map Utf8.bytes)
      natAbsSymbolBytes && !@List.contains _ (@List.instBEq _ instBEqOfDecidableEq)
      ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes) natAbsSymbolBytes

/-- `natAbsSelected` is the test of `EmitC.NatAbsClight.symbol` by the strings (`natAbsSymbolBytes_eq`,
`Utf8.contains_map_bytes`). -/
theorem natAbsSelected_eq (items : List Surface.ExternalItem) :
    natAbsSelected items =
      ((functionDeclarationNames items).contains EmitC.NatAbsClight.symbol &&
        !(functionDefinitionNames items ++ headerFunctionNames).contains EmitC.NatAbsClight.symbol) := by
  rw [natAbsSelected, natAbsSymbolBytes_eq, Utf8.contains_map_bytes, Utf8.contains_map_bytes]

/-- The names by which `natCompareBodies` and `intArithBodies` select their bodies: the names of
the function declarations of `items`, then, when `natAbsSelected items`, the names
`EmitC.NatAbsClight.calleeNames` of the functions that `lean_nat_abs` calls and other tables
define (`lean_int_dec_lt`, which selects the comparison `lean_int_lt`, and `lean_int_neg`). -/
def selectionDeclarationNames (items : List Surface.ExternalItem) : List String :=
  functionDeclarationNames items ++ if natAbsSelected items then EmitC.NatAbsClight.calleeNames else []

/-- The UTF-8 bytes of `selectionDeclarationNames items` (`selectionDeclarationBytes_eq`), with the
names of `EmitC.NatAbsClight.calleeNames` given by their pre-encoded bytes `natAbsCalleeBytes`. -/
def selectionDeclarationBytes (items : List Surface.ExternalItem) : List (List UInt8) :=
  (functionDeclarationNames items).map Utf8.bytes ++ if natAbsSelected items then natAbsCalleeBytes else []

/-- `selectionDeclarationBytes items` is the bytes of `selectionDeclarationNames items`
(`natAbsCalleeBytes_eq`). -/
theorem selectionDeclarationBytes_eq (items : List Surface.ExternalItem) :
    selectionDeclarationBytes items = (selectionDeclarationNames items).map Utf8.bytes := by
  unfold selectionDeclarationBytes selectionDeclarationNames
  rw [natAbsCalleeBytes_eq, List.map_append]
  cases natAbsSelected items <;> rfl

/-- At a unit that does not select `lean_nat_abs`, the selection names are the names of its
function declarations. -/
theorem selectionDeclarationNames_of_natAbsSelected_eq_false {items : List Surface.ExternalItem}
    (noNatAbs : natAbsSelected items = false) :
    selectionDeclarationNames items = functionDeclarationNames items := by
  simp [selectionDeclarationNames, noNatAbs]

/--
The comparisons of `EmitC.NatCompareClight.comparisons` whose definitions
`lowerTranslationUnit` adds to the definitions of `items`: those whose `dec` wrapper (such as
`lean_nat_dec_eq` or `lean_int_dec_lt`, which `lean.h` defines `static inline`) a name of
`selectionDeclarationNames items` is (a function that `items` declares, or a function that
`lean_nat_abs` calls when `natAbsSelected items`), that `items` does not define, and that
`headerFunctionNames` does not list.
-/
def natCompareBodies (items : List Surface.ExternalItem) :
    List EmitC.NatCompareClight.Comparison :=
  Utf8.selectByBytes natCompareDecBytes EmitC.NatCompareClight.comparisons
    (selectionDeclarationBytes items)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- `natCompareBodies` is the filter of `EmitC.NatCompareClight.comparisons` by the `dec` wrappers that
`selectionDeclarationNames items` lists, that `items` does not define, and that `headerFunctionNames` does not list
(`natCompareDecBytes_eq`, `selectionDeclarationBytes_eq`, `Utf8.selectByBytes_map`). -/
theorem natCompareBodies_eq (items : List Surface.ExternalItem) :
    natCompareBodies items =
      EmitC.NatCompareClight.comparisons.filter fun comparison =>
        (selectionDeclarationNames items).contains comparison.dec &&
          !(functionDefinitionNames items ++ headerFunctionNames).contains comparison.dec := by
  rw [natCompareBodies, natCompareDecBytes_eq, selectionDeclarationBytes_eq]
  exact Utf8.selectByBytes_map (fun comparison : EmitC.NatCompareClight.Comparison => comparison.dec) _ _ _

/--
The kinds of `EmitC.OfNatClight.Kind.all` whose `ofBitVec` function (`lean_uint8_of_nat_mk`,
`lean_uint16_of_nat_mk`, `lean_uint32_of_nat_mk`, `lean_uint64_of_nat_mk` and
`lean_usize_of_nat_mk`, `lean.h` lines 2254, 2292, 2329, 2367 and 2445, which `lean.h` defines
`static inline`; the C functions of `UInt8.ofBitVec`, …, `USize.ofBitVec`) `lowerTranslationUnit`
adds to the definitions of `items`: those that `items` declares, does not define, and that
`headerFunctionNames` does not list.
-/
def ofBitVecBodies (items : List Surface.ExternalItem) : List EmitC.OfNatClight.Kind :=
  Utf8.selectByBytes ofBitVecSymbolBytes EmitC.OfNatClight.Kind.all
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- `ofBitVecBodies` is the filter of `EmitC.OfNatClight.Kind.all` by the `ofBitVec` symbols that `items` declares,
does not define, and that `headerFunctionNames` does not list (`ofBitVecSymbolBytes_eq`, `Utf8.selectByBytes_map`). -/
theorem ofBitVecBodies_eq (items : List Surface.ExternalItem) :
    ofBitVecBodies items =
      EmitC.OfNatClight.Kind.all.filter fun kind =>
        (functionDeclarationNames items).contains kind.mkSymbol &&
          !(functionDefinitionNames items ++ headerFunctionNames).contains kind.mkSymbol := by
  rw [ofBitVecBodies, ofBitVecSymbolBytes_eq]
  exact Utf8.selectByBytes_map (fun kind : EmitC.OfNatClight.Kind => kind.mkSymbol) _ _ _

/-- Whether `lowerTranslationUnit` adds an internal `lean_dec` (`lean.h` line 750, which `lean.h`
defines `static inline`) to the definitions of `items`: whether `ofBitVecBodies items`, whose
bodies call it, is not empty, and neither the function definitions of `items` nor
`headerFunctionNames` name `lean_dec`. -/
def decBody (items : List Surface.ExternalItem) : Bool :=
  !(ofBitVecBodies items).isEmpty &&
    !@List.contains _ (@List.instBEq _ instBEqOfDecidableEq)
      ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes) decNameBytes

/-- `decBody` is the test of `ofBitVecBodies items` and of the name `lean_dec` by the strings (`decNameBytes_eq`,
`Utf8.contains_map_bytes`). -/
theorem decBody_eq (items : List Surface.ExternalItem) :
    decBody items =
      (!(ofBitVecBodies items).isEmpty &&
        !(functionDefinitionNames items ++ headerFunctionNames).contains "lean_dec") := by
  rw [decBody, decNameBytes_eq, Utf8.contains_map_bytes]

/-- The C symbols of the definitions of `ofBitVecUnitDefinitions`: the symbols of
`ofBitVecBodies items`, then `lean_dec` when `decBody items`. -/
def ofBitVecSymbols (items : List Surface.ExternalItem) : List String :=
  (ofBitVecBodies items).map (·.mkSymbol) ++ if decBody items then ["lean_dec"] else []

/--
The kinds of `EmitC.OfNatClight.Kind.all` whose conversion (`lean_uint8_of_nat`,
`lean_uint16_of_nat`, `lean_uint32_of_nat`, `lean_uint64_of_nat` and `lean_usize_of_nat`, `lean.h`
lines 2252, 2290, 2327, 2365 and 2443, which `lean.h` defines `static inline`)
`lowerTranslationUnit` adds to the definitions of `items`: those that `items` declares or whose
`ofBitVec` function `ofBitVecBodies items` selects (its body calls the conversion), that `items`
does not define, and that `headerFunctionNames` does not list.
-/
def ofNatBodies (items : List Surface.ExternalItem) : List EmitC.OfNatClight.Kind :=
  ((ofNatSymbolBytes.zip EmitC.OfNatClight.Kind.all).filter fun pair =>
    (@List.contains _ (@List.instBEq _ instBEqOfDecidableEq) ((functionDeclarationNames items).map Utf8.bytes) pair.1 ||
        (ofBitVecBodies items).contains pair.2) &&
      !@List.contains _ (@List.instBEq _ instBEqOfDecidableEq)
        ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes) pair.1).map (·.2)

/-- `ofNatBodies` is the filter of `EmitC.OfNatClight.Kind.all` by the conversion symbols that `items` declares or
whose `ofBitVec` function `ofBitVecBodies items` selects, that `items` does not define, and that
`headerFunctionNames` does not list (`ofNatSymbolBytes_eq`, `Utf8.contains_map_bytes`). -/
theorem ofNatBodies_eq (items : List Surface.ExternalItem) :
    ofNatBodies items =
      EmitC.OfNatClight.Kind.all.filter fun kind =>
        ((functionDeclarationNames items).contains kind.symbol ||
            (ofBitVecBodies items).contains kind) &&
          !(functionDefinitionNames items ++ headerFunctionNames).contains kind.symbol := by
  rw [ofNatBodies, ofNatSymbolBytes_eq]
  generalize EmitC.OfNatClight.Kind.all = table
  induction table with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, Utf8.contains_map_bytes] at ih ⊢
    split <;> simp only [List.map_cons, ih]

/--
The kinds of `EmitC.OfNatClight.Kind.all` whose signed conversion (`lean_int8_of_nat`,
`lean_int16_of_nat`, `lean_int32_of_nat`, `lean_int64_of_nat` and `lean_isize_of_nat`, `lean.h`
lines 2512, 2653, 2793, 2933 and 3075, which `lean.h` defines `static inline`)
`lowerTranslationUnit` adds to the definitions of `items`: those that `items` declares, does not
define, and that `headerFunctionNames` does not list.
-/
def intOfNatBodies (items : List Surface.ExternalItem) : List EmitC.OfNatClight.Kind :=
  Utf8.selectByBytes intOfNatSymbolBytes EmitC.OfNatClight.Kind.all
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- `intOfNatBodies` is the filter of `EmitC.OfNatClight.Kind.all` by the signed conversion symbols that `items`
declares, does not define, and that `headerFunctionNames` does not list (`intOfNatSymbolBytes_eq`,
`Utf8.selectByBytes_map`). -/
theorem intOfNatBodies_eq (items : List Surface.ExternalItem) :
    intOfNatBodies items =
      EmitC.OfNatClight.Kind.all.filter fun kind =>
        (functionDeclarationNames items).contains kind.intSymbol &&
          !(functionDefinitionNames items ++ headerFunctionNames).contains kind.intSymbol := by
  rw [intOfNatBodies, intOfNatSymbolBytes_eq]
  exact Utf8.selectByBytes_map (fun kind : EmitC.OfNatClight.Kind => kind.intSymbol) _ _ _

/--
Whether `lowerTranslationUnit` adds `lean_nat_to_int` (`lean.h` lines 1977-1987, which `lean.h`
defines `static inline`; the C function of `Int.ofNat`) and the external `lean_big_size_t_to_int`
(`lean.h` line 1942) that its big branch calls to the definitions of `items`: whether `items`
declares `lean_nat_to_int`, does not define it, and `headerFunctionNames` does not list it.
-/
def natToIntBody (items : List Surface.ExternalItem) : Bool :=
  @List.contains _ (@List.instBEq _ instBEqOfDecidableEq) ((functionDeclarationNames items).map Utf8.bytes)
      natToIntSymbolBytes && !@List.contains _ (@List.instBEq _ instBEqOfDecidableEq)
      ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes) natToIntSymbolBytes

/-- `natToIntBody` is the test of `EmitC.NatToIntClight.symbol` by the strings (`natToIntSymbolBytes_eq`,
`Utf8.contains_map_bytes`). -/
theorem natToIntBody_eq (items : List Surface.ExternalItem) :
    natToIntBody items =
      ((functionDeclarationNames items).contains EmitC.NatToIntClight.symbol &&
        !(functionDefinitionNames items ++ headerFunctionNames).contains EmitC.NatToIntClight.symbol) := by
  rw [natToIntBody, natToIntSymbolBytes_eq, Utf8.contains_map_bytes, Utf8.contains_map_bytes]

/-- The C symbols of the definitions of `natToIntDefinitions`: `lean_big_size_t_to_int` and
`lean_nat_to_int` when `natToIntBody items`, none otherwise. -/
def natToIntSymbols (items : List Surface.ExternalItem) : List String :=
  if natToIntBody items then [EmitC.NatToIntClight.bigName, EmitC.NatToIntClight.symbol] else []

/-- The definitions of `lean_nat_to_int` that `lowerTranslationUnit` adds to the definitions of
`items` when `natToIntBody items`, none otherwise: the external `lean_big_size_t_to_int`
(`EmitC.NatToIntClight.bigFundef` of `EmitC.NatToIntClight.bigExternal context`), then the Clight1
function `EmitC.NatToIntClight.clight1NatToIntFunction` over the identifiers
`EmitC.NatToIntClight.identifiersIn context`, at `pointerType context.leanObjectType`. Its calls of
`lean_is_scalar` and `lean_unbox` go to the adapted `lean_is_scalar` of `ofNatIsScalarNames` or of
the comparison definitions and to the `lean_unbox` of the header. -/
def natToIntDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) :=
  if natToIntBody items then do
    let ids ← EmitC.NatToIntClight.identifiersIn context
    let symbol ← EmitC.UIntHeaderClight.identifierIn context EmitC.NatToIntClight.symbol
    pure [(ids.big, .function (EmitC.NatToIntClight.bigFundef (pointerType context.leanObjectType)
        (EmitC.NatToIntClight.bigExternal context))),
      (symbol, .function (.internal (EmitC.NatToIntClight.clight1NatToIntFunction
        (pointerType context.leanObjectType) ids)))]
  else pure []

/--
The kinds of `EmitC.OfNatClight.Kind.all` whose `Int` conversion (`lean_int8_of_int`,
`lean_int16_of_int`, `lean_int32_of_int`, `lean_int64_of_int` and `lean_isize_of_int`, `lean.h`
lines 2500, 2641, 2781, 2921 and 3063, which `lean.h` defines `static inline`)
`lowerTranslationUnit` adds to the definitions of `items`: those that `items` declares, does not
define, and that `headerFunctionNames` does not list.
-/
def ofIntBodies (items : List Surface.ExternalItem) : List EmitC.OfNatClight.Kind :=
  Utf8.selectByBytes ofIntSymbolBytes EmitC.OfNatClight.Kind.all
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- `ofIntBodies` is the filter of `EmitC.OfNatClight.Kind.all` by the `Int` conversion symbols that `items`
declares, does not define, and that `headerFunctionNames` does not list (`ofIntSymbolBytes_eq`,
`Utf8.selectByBytes_map`). -/
theorem ofIntBodies_eq (items : List Surface.ExternalItem) :
    ofIntBodies items =
      EmitC.OfNatClight.Kind.all.filter fun kind =>
        (functionDeclarationNames items).contains kind.ofIntSymbol &&
          !(functionDefinitionNames items ++ headerFunctionNames).contains kind.ofIntSymbol := by
  rw [ofIntBodies, ofIntSymbolBytes_eq]
  exact Utf8.selectByBytes_map (fun kind : EmitC.OfNatClight.Kind => kind.ofIntSymbol) _ _ _

/-- The definition of `lean_scalar_to_int64` (`lean.h` line 1961, which `lean.h` defines
`static inline`) that the bodies of `ofIntBodies items` call:
`EmitC.OfNatClight.scalarToInt64Definition` when `ofIntBodies items` is not empty and neither the
function definitions of `items` nor `headerFunctionNames` name `lean_scalar_to_int64`, and none
otherwise. -/
def scalarToInt64Bodies (items : List Surface.ExternalItem) :
    List EmitC.UIntHeaderClight.Definition :=
  if (ofIntBodies items).isEmpty ||
      @List.contains _ (@List.instBEq _ instBEqOfDecidableEq)
        ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes) scalarToInt64NameBytes then []
  else [EmitC.OfNatClight.scalarToInt64Definition]

/-- `scalarToInt64Bodies` is the test of `ofIntBodies items` and of `EmitC.NatCompareClight.scalarToInt64Name` by
the strings (`scalarToInt64NameBytes_eq`, `Utf8.contains_map_bytes`). -/
theorem scalarToInt64Bodies_eq (items : List Surface.ExternalItem) :
    scalarToInt64Bodies items =
      if (ofIntBodies items).isEmpty ||
          (functionDefinitionNames items ++ headerFunctionNames).contains
            EmitC.NatCompareClight.scalarToInt64Name then []
      else [EmitC.OfNatClight.scalarToInt64Definition] := by
  rw [scalarToInt64Bodies, scalarToInt64NameBytes_eq, Utf8.contains_map_bytes]

/-- The declaration of the adapted `lean_is_scalar` that the bodies of `ofNatBodies items`,
`intOfNatBodies items`, `ofIntBodies items` and `natToIntDefinitions` call, when the comparison
definitions (`natCompareBodies items`) do not declare it already: the name `lean_is_scalar` when
one of `ofNatBodies items`, `intOfNatBodies items` and `ofIntBodies items` is not empty or
`natToIntBody items` holds, and `natCompareBodies items` is empty, and no name otherwise. -/
def ofNatIsScalarNames (items : List Surface.ExternalItem) : List String :=
  if ((ofNatBodies items).isEmpty && (intOfNatBodies items).isEmpty &&
        (ofIntBodies items).isEmpty && !natToIntBody items) ||
      !(natCompareBodies items).isEmpty then []
  else [EmitC.NatCompareClight.isScalarName]

/-- The kinds of `EmitC.IntArithClight.Kind.all` whose functions (`lean_int_neg`, `lean_int_add`,
`lean_int_sub` and `lean_int_mul`, `lean.h` lines 1989-2026, and the division functions
`lean_int_div`, `lean_int_ediv`, `lean_int_mod` and `lean_int_emod`, lines 2028-2050, 2109-2141,
2076-2098 and 2143-2173, which `lean.h` defines `static inline`)
`lowerTranslationUnit` adds to the definitions of `items`: those that `selectionDeclarationNames
items` lists (that `items` declares, or `lean_int_neg`, which `lean_nat_abs` calls, when
`natAbsSelected items`), that `items` does not define, and that `headerFunctionNames` does not
list. -/
def intArithBodies (items : List Surface.ExternalItem) : List EmitC.IntArithClight.Kind :=
  Utf8.selectByBytes intArithSymbolBytes EmitC.IntArithClight.Kind.all
    (selectionDeclarationBytes items)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- The flags of `intArithDefinitions` (`EmitC.IntArithClight.definitionsIn`): whether it adds the
adapted `lean_is_scalar` (when neither `ofNatIsScalarNames items` nor the comparison definitions of
`natCompareBodies items` declare it), `lean_scalar_to_int64` (when `scalarToInt64Bodies items`
does not and neither the function definitions of `items` nor `headerFunctionNames` name it) and
`lean_int64_to_int` (when neither names it). -/
def intArithFlags (items : List Surface.ExternalItem) : Bool × Bool × Bool :=
  let defined := (functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes
  ((ofNatIsScalarNames items).isEmpty && (natCompareBodies items).isEmpty,
    (scalarToInt64Bodies items).isEmpty &&
      !@List.contains _ (@List.instBEq _ instBEqOfDecidableEq) defined scalarToInt64NameBytes,
    !@List.contains _ (@List.instBEq _ instBEqOfDecidableEq) defined int64ToIntNameBytes)

/-- The fourth flag of `intArithDefinitions` (`EmitC.IntArithClight.definitionsIn`): whether it
adds the Clight1 `lean_scalar_to_int`, which the division functions call: when a kind of
`intArithBodies items` calls it (`EmitC.IntArithClight.Kind.callsScalarToInt`) and the comparison
definitions of `natCompareBodies items` do not define it (an `Int` order of their selection,
`EmitC.NatCompareClight.scalarToIntDefinitions`). -/
def intArithScalarToInt (items : List Surface.ExternalItem) : Bool :=
  (intArithBodies items).any (·.callsScalarToInt) &&
    !(natCompareBodies items).any (·.fastPath.isInt)

/-- The C symbols of the definitions of `intArithDefinitions`
(`EmitC.IntArithClight.symbolsOf`). -/
def intArithSymbols (items : List Surface.ExternalItem) : List String :=
  EmitC.IntArithClight.symbolsOf (intArithBodies items) (intArithFlags items).1
    (intArithFlags items).2.1 (intArithFlags items).2.2 (intArithScalarToInt items)

/-- The signed conversions declared by this unit but defined only in
`lean.h`, including `lean_int64_to_int_sint`. -/
def toIntBodies (items : List Surface.ExternalItem) : List EmitC.IntArithClight.ToInt :=
  Utf8.selectByBytes (toIntSymbolBytes ++ [Utf8.bytes EmitC.IntArithClight.ToInt.int64.symbol])
    EmitC.IntArithClight.ToInt.all
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- The flag of `signedDefinitions` (`EmitC.IntArithClight.toIntDefinitionsIn`): whether it adds
`lean_int64_to_int`, which the conversions of `toIntBodies items` call, with
`lean_big_int64_to_int`: when `intArithDefinitions` adds no definition (`intArithBodies items` is
empty) and neither the function definitions of `items` nor `headerFunctionNames` name it (the
third flag of `intArithFlags`). -/
def toIntInt64ToInt (items : List Surface.ExternalItem) : Bool :=
  (intArithBodies items).isEmpty && (intArithFlags items).2.2

/-- The unsigned conversion with a heap-input contract needs its external
helper. Preserve any function already defined by the translation unit. -/
def ofNatBigKinds (items : List Surface.ExternalItem) : List EmitC.OfNatClight.Kind :=
  (ofNatBodies items).filter fun kind =>
    kind == .uint64 && !@List.contains _ (@List.instBEq _ instBEqOfDecidableEq)
      ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)
      (Utf8.bytes kind.bigSymbol)

/-- The kinds of `EmitC.OfNatClight.Kind.all` whose large branch `lean_intN_of_big_int` (`lean.h`
lines 2499, 2640, 2780, 2920 and 3062, which the runtime defines) the bodies of
`intOfNatBodies items` and `ofIntBodies items` call. -/
def intBigKinds (items : List Surface.ExternalItem) : List EmitC.OfNatClight.Kind :=
  EmitC.OfNatClight.Kind.all.filter fun kind =>
    (intOfNatBodies items).contains kind || (ofIntBodies items).contains kind

/-- The C symbols of the definitions of `signedDefinitions`: those of the conversions of
`toIntBodies items` (`EmitC.IntArithClight.toIntSymbolsOf` at the flag `toIntInt64ToInt items`),
then `lean_intN_of_big_int` of each kind of `intBigKinds items`
(`EmitC.OfNatClight.Kind.intBigSymbol`). -/
def signedSymbols (items : List Surface.ExternalItem) : List String :=
  EmitC.IntArithClight.toIntSymbolsOf (toIntBodies items) (toIntInt64ToInt items) ++
    (intBigKinds items).map (·.intBigSymbol)

/-- The kinds of `EmitC.NatArithClight.Kind.all` whose functions (`lean_nat_add`,
`lean_nat_sub`, `lean_nat_div`, `lean_nat_mod` and `lean_nat_mul`, `lean.h` lines 1731-1749,
1751-1765, 1767-1778 and 1794-1805, `lean_nat_land`, `lean_nat_lor` and `lean_nat_lxor`, lines
1853-1875, and `lean_nat_shiftr`, lines 1910-1919, which `lean.h` defines `static inline`)
`lowerTranslationUnit` adds to the definitions of `items`: those that `items` declares, does not
define, and that `headerFunctionNames` does not list. -/
def natArithBodies (items : List Surface.ExternalItem) : List EmitC.NatArithClight.Kind :=
  Utf8.selectByBytes natArithSymbolBytes EmitC.NatArithClight.Kind.all
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- The declaration of the adapted `lean_is_scalar` that the bodies of `natArithBodies items`
call, when no earlier part of the header definitions declares it: the name `lean_is_scalar` when
`natArithBodies items` is not empty, the first flag of `intArithFlags items` holds (neither
`ofNatIsScalarNames items` nor the comparison definitions of `natCompareBodies items` declare it)
and `intArithBodies items` is empty (so `intArithDefinitions` does not declare it either), and no
name otherwise. -/
def natArithIsScalarNames (items : List Surface.ExternalItem) : List String :=
  if (natArithBodies items).isEmpty || !(intArithFlags items).1 ||
      !(intArithBodies items).isEmpty then []
  else [EmitC.NatCompareClight.isScalarName]

/-- The C symbols of the definitions of `natArithDefinitions`: `natArithIsScalarNames items`, then
for each kind of `natArithBodies items` its slow path `lean_nat_big_<op>` and its symbol. -/
def natArithSymbols (items : List Surface.ExternalItem) : List String :=
  natArithIsScalarNames items ++
    (natArithBodies items).flatMap fun kind => [kind.bigName, kind.symbol]

/-- The C symbols of the definitions of `natAbsDefinitions`: `lean_big_int_to_nat`,
`lean_int_to_nat` and `lean_nat_abs` when `natAbsSelected items`, none otherwise. -/
def natAbsSymbols (items : List Surface.ExternalItem) : List String :=
  if natAbsSelected items then
    [EmitC.NatAbsClight.bigName, EmitC.NatAbsClight.toNatName, EmitC.NatAbsClight.symbol]
  else []

/-- The kinds of `EmitC.DivExactClight.Kind.all` whose functions (`lean_nat_div_exact` and
`lean_int_div_exact`, `lean.h` lines 1780-1792 and 2052-2074, which `lean.h` defines `static
inline`; the C functions of `Nat.divExact` and `Int.divExact`) `lowerTranslationUnit` adds to the
definitions of `items`: those that `items` declares, does not define, and that
`headerFunctionNames` does not list. -/
def divExactBodies (items : List Surface.ExternalItem) : List EmitC.DivExactClight.Kind :=
  Utf8.selectByBytes divExactSymbolBytes EmitC.DivExactClight.Kind.all
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- `divExactBodies` is the filter of `EmitC.DivExactClight.Kind.all` by the symbols that `items`
declares, does not define, and that `headerFunctionNames` does not list (`divExactSymbolBytes_eq`,
`Utf8.selectByBytes_map`). -/
theorem divExactBodies_eq (items : List Surface.ExternalItem) :
    divExactBodies items =
      EmitC.DivExactClight.Kind.all.filter fun kind =>
        (functionDeclarationNames items).contains kind.symbol &&
          !(functionDefinitionNames items ++ headerFunctionNames).contains kind.symbol := by
  rw [divExactBodies, divExactSymbolBytes_eq]
  exact Utf8.selectByBytes_map (fun kind : EmitC.DivExactClight.Kind => kind.symbol) _ _ _

/-- The flags of `divExactDefinitions` (`EmitC.DivExactClight.definitionsIn`): whether it adds
- the adapted `lean_is_scalar`: when no earlier part of the header definitions declares it (the
  first flag of `intArithFlags items` holds, and `intArithBodies items` and `natArithBodies items`
  are empty);
- `lean_int64_to_int` with `lean_big_int64_to_int`: when a kind of `divExactBodies items` is
  `.int`, the third flag of `intArithFlags items` holds (neither the function definitions of
  `items` nor `headerFunctionNames` name it), and `intArithBodies items` and `toIntBodies items`
  are empty (so neither `intArithDefinitions` nor `signedDefinitions` adds it);
- the Clight1 `lean_scalar_to_int`: when a kind is `.int` and neither an `Int` order of
  `natCompareBodies items` nor `intArithScalarToInt items` defines it. -/
def divExactFlags (items : List Surface.ExternalItem) : Bool × Bool × Bool :=
  let int := (divExactBodies items).any (·.isInt)
  ((intArithFlags items).1 && (intArithBodies items).isEmpty && (natArithBodies items).isEmpty,
    int && (intArithFlags items).2.2 && (intArithBodies items).isEmpty &&
      (toIntBodies items).isEmpty,
    int && !(natCompareBodies items).any (·.fastPath.isInt) && !intArithScalarToInt items)

/-- The C symbols of the definitions of `divExactDefinitions`
(`EmitC.DivExactClight.symbolsOf` at `divExactFlags items`). -/
def divExactSymbols (items : List Surface.ExternalItem) : List String :=
  EmitC.DivExactClight.symbolsOf (divExactBodies items) (divExactFlags items).1
    (divExactFlags items).2.1 (divExactFlags items).2.2

/--
The function names whose prototypes in `items` `lowerTranslationUnit` lowers to no external
function: the names of the function definitions of `items`, then `headerFunctionNames`, then the
symbols of `scalarBodies items`, then the symbols that `EmitC.NatCompareClight.definitionsIn`
defines for `natCompareBodies items` (`lean_is_scalar`, `lean_scalar_to_int` when an `Int` order
is selected, and for each comparison its slow path, the comparison and its `dec` wrapper), then
`ofNatIsScalarNames items`, the symbols of `ofNatBodies items` and `ofNatBigKinds items`, the signed symbols of
`intOfNatBodies items`, the symbol of `scalarToInt64Bodies items`, the `Int` symbols of
`ofIntBodies items`, `natToIntSymbols items`, `ofBitVecSymbols items`,
`intArithSymbols items`, `signedSymbols items`, `natArithSymbols items`, `natAbsSymbols items`
and `divExactSymbols items`.
Generated C includes `lean.h`, so a prototype of a function that `lean.h` defines `static inline`
takes the internal linkage of that definition and refers to it (C11 6.2.2p4-5).
The appends nest to the right (`l₁ ++ (l₂ ++ …)`): an evaluation of the list copies each element
once, where a left-nested append of the 16 lists copies the elements of the first list at each
of the 15 appends.
-/
def definedFunctionNames (items : List Surface.ExternalItem) : List String :=
  functionDefinitionNames items ++ (headerFunctionNames ++
    ((scalarBodies items).map (·.symbol) ++
    (EmitC.NatCompareClight.symbolsOf (natCompareBodies items) ++
    (ofNatIsScalarNames items ++ ((ofNatBodies items).map (·.symbol) ++
    ((ofNatBigKinds items).map (·.bigSymbol) ++
    ((intOfNatBodies items).map (·.intSymbol) ++ ((scalarToInt64Bodies items).map (·.symbol) ++
    ((ofIntBodies items).map (·.ofIntSymbol) ++ (natToIntSymbols items ++
    (ofBitVecSymbols items ++ (intArithSymbols items ++ (signedSymbols items ++
    (natArithSymbols items ++ (natAbsSymbols items ++ divExactSymbols items)))))))))))))))

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The once-cell tests compare strings by their UTF-8 bytes (`Utf8.decEq`, which is `instDecidableEqString` by
`Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide `String.decEq`. -/

/-- Whether `item` is a global of the type `lean_once_cell_t`: the once cell `c_once` of a closed
term `c` (EmitC's `emitFnDeclClosed`, `Direct.emitDeclarationItems`). -/
def isOnceCellDefinition : Surface.ExternalItem → Bool
  | .globalDefinition { type := .named name, .. } => name == EmitC.OnceCellClight.typeName
  | _ => false

/-- Whether `item` is the once cell `name`: a global of the type `lean_once_cell_t` named `name`
(`isOnceCellDefinition`). -/
def isOnceCellNamed (name : String) : Surface.ExternalItem → Bool
  | .globalDefinition { type := .named typeName, name := cellName, .. } =>
      typeName == EmitC.OnceCellClight.typeName && cellName == name
  | _ => false

end ByteComparisons

/-- Whether `item` is the slot of a closed term of `items` that EmitC reads through the scalar once
read `kind`: a global `c` of the Surface C type `kind.surfaceType` (`ScalarOnceKind.isSurfaceType`)
whose once cell `c_once` `items` defines, the two globals that EmitC emits for a closed term
(`Direct.emitDeclarationItems`) of the IR type of `kind`. -/
def isScalarOnceSlot (items : List Surface.ExternalItem)
    (kind : EmitC.OnceHeaderClight.ScalarOnceKind) : Surface.ExternalItem → Bool
  | .globalDefinition definition =>
      kind.isSurfaceType definition.type &&
        items.any (isOnceCellNamed (definition.name ++ "_once"))
  | _ => false

/-- The scalar once reads (`lean_uint8_once` to `lean_float_once`) whose functions
`lowerTranslationUnit` adds to the definitions of `items`: those of which `items` defines the slot
of a closed term (`isScalarOnceSlot`), in the order of `ScalarOnceKind.all`. -/
def scalarOnceKinds (items : List Surface.ExternalItem) :
    List EmitC.OnceHeaderClight.ScalarOnceKind :=
  EmitC.OnceHeaderClight.ScalarOnceKind.all.filter fun kind =>
    items.any (isScalarOnceSlot items kind)

/-- The definition of the scalar once read `kind` (`lean.h` lines 3828-3889): the Clight1 function
`EmitC.OnceHeaderClight.clight1TypedFunction` of the identifiers
`EmitC.OnceHeaderClight.scalarIdentifiers context kind`, at the Clight type to which the slot type
`kind.surfaceType` lowers, under the identifier of `kind.onceName`. -/
def scalarOnceDefinition (context : Context) (kind : EmitC.OnceHeaderClight.ScalarOnceKind) :
    Result (Clight.Ident × Clight.GlobDef) := do
  let ids ← EmitC.OnceHeaderClight.scalarIdentifiers context kind
  let valueType ← ofType context kind.surfaceType
  pure (ids.once,
    .function (.internal (EmitC.OnceHeaderClight.clight1TypedFunction ids valueType)))

/--
The definitions of the once reads of `lean.h` that `lowerTranslationUnit` adds to the definitions
of `items`: `lean_obj_once` (`lean.h` lines 3821-3826) when `items` defines a once cell
(`isOnceCellDefinition`), as the Clight1 function `EmitC.OnceHeaderClight.clight1Function`, then
the scalar once read of each kind of `scalarOnceKinds items` (`scalarOnceDefinition`), as
`EmitC.OnceHeaderClight.clight1TypedFunction` at the type of its slot. Their parameters live in
memory like those of every lowered function. EmitC emits no prototype of a once read: a unit reads
a closed term only through the cells it defines, as `lean_obj_once(&c, &c_once, _init_c)` or
`lean_uint8_once(&c, &c_once, _init_c)`, so a unit that calls `lean_obj_once` defines a once cell,
and one that calls the scalar once read `kind` defines the slot and the cell of a closed term of
the IR type of `kind`. The cold paths of the scalar once reads (`lean_uint8_once_cold` and the
others) are declared among the external functions of the program
(`RuntimeHeaderClight.scalarOnceColdSpec`), as `lean_obj_once_cold` is.
-/
def onceDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let objectDefinitions ←
    (if items.any isOnceCellDefinition then do
      let ids ← EmitC.OnceHeaderClight.identifiers context
      pure [(ids.once, .function (.internal (EmitC.OnceHeaderClight.clight1Function ids)))]
    else
      pure [])
  let scalarDefinitions ← (scalarOnceKinds items).mapM (scalarOnceDefinition context)
  pure (objectDefinitions ++ scalarDefinitions)

/-- The definitions of the `lean_uintN_of_nat`, `lean_intN_of_nat` and `lean_intN_of_int`
functions that `lowerTranslationUnit` adds to the definitions of `items`: the adapted
`lean_is_scalar` (`AdaptedHeader.isScalarFundef`) at each name of `ofNatIsScalarNames items`, then
the table body of each kind of `ofNatBodies items` (`EmitC.OfNatClight.definition`,
`EmitC.UIntHeaderClight.headerDefinition`), its external helpers from `ofNatBigKinds items`,
then the table body of each kind of `intOfNatBodies items`
(`EmitC.OfNatClight.intDefinition`), then the table body of `lean_scalar_to_int64` of
`scalarToInt64Bodies items`, then that of each kind of `ofIntBodies items`
(`EmitC.OfNatClight.ofIntDefinition`), then `natToIntDefinitions context items`.
The signed helpers `lean_intN_of_big_int` are declared by `signedDefinitions`. -/
def ofNatDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let isScalar ← (ofNatIsScalarNames items).mapM fun name => do
    let identifier ← EmitC.UIntHeaderClight.identifierIn context name
    pure (identifier,
      Clight.GlobDef.function
        (AdaptedHeader.isScalarFundef (pointerType context.leanObjectType)))
  let bodies ← (ofNatBodies items).mapM fun kind =>
    EmitC.UIntHeaderClight.headerDefinition context (EmitC.OfNatClight.definition kind)
  let bigNat ← (ofNatBigKinds items).mapM fun kind => do
    let identifier ← EmitC.UIntHeaderClight.identifierIn context kind.bigSymbol
    let args := [pointerType context.leanObjectType]
    let signature := externalSignature args kind.width.type Clight.defaultCallingConvention
    pure (identifier, Clight.GlobDef.function (.external
      (externalFunction context kind.bigSymbol signature) args kind.width.type
      Clight.defaultCallingConvention))
  let intBodies ← (intOfNatBodies items).mapM fun kind =>
    EmitC.UIntHeaderClight.headerDefinition context (EmitC.OfNatClight.intDefinition kind)
  let scalarToInt64 ← (scalarToInt64Bodies items).mapM
    (EmitC.UIntHeaderClight.headerDefinition context)
  let ofIntBodies ← (ofIntBodies items).mapM fun kind =>
    EmitC.UIntHeaderClight.headerDefinition context (EmitC.OfNatClight.ofIntDefinition kind)
  let natToInt ← natToIntDefinitions context items
  pure (isScalar ++ bodies ++ bigNat ++ intBodies ++ scalarToInt64 ++ ofIntBodies ++ natToInt)

/-- The definitions of the `ofBitVec` functions that `lowerTranslationUnit` adds to the
definitions of `items`: the table body of each kind of `ofBitVecBodies items`
(`EmitC.OfNatClight.ofBitVecDefinition`, `EmitC.UIntHeaderClight.headerDefinition`), then, when
`decBody items`, the internal `lean_dec`: the Clight1 body
`EmitC.GeneratedMain.DataRuntimeHeaderClight.decFunction` that the header of
`Config.lp64InlineClosure` defines, over the identifiers of
`EmitC.GeneratedMain.DataRuntimeHeaderClight.identifiers`, as `EmitC.OfNatClight.ofBitVecUnit`
lists them for all five kinds. The bodies call the conversions of `ofNatBodies items`; the calls
of `lean_is_scalar` go to the adapted `lean_is_scalar` (`ofNatIsScalarNames items`, or the
comparison definitions), and `lean_dec` calls the external `lean_dec_ref` of the header. -/
def ofBitVecUnitDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let bodies ← (ofBitVecBodies items).mapM fun kind =>
    EmitC.UIntHeaderClight.headerDefinition context (EmitC.OfNatClight.ofBitVecDefinition kind)
  if decBody items then do
    let inlineIds ← EmitC.GeneratedMain.InlineHeaderClight.identifiers context
    let initializationIds ← EmitC.RuntimeHeaderClight.identifiers context
    let ids ← EmitC.GeneratedMain.DataRuntimeHeaderClight.identifiers context inlineIds
      initializationIds
    pure (bodies ++ [(ids.release.dec, .function (.internal
      (EmitC.GeneratedMain.DataRuntimeHeaderClight.decFunction ids.release)))])
  else
    pure bodies

/-- The definitions of the `Int` functions of `intArithBodies items` that `lowerTranslationUnit`
adds to the definitions of `items` (`EmitC.IntArithClight.definitionsIn` at the flags
`intArithFlags items` and `intArithScalarToInt items`). Their fast paths call `lean_is_scalar`,
`lean_scalar_to_int64`, `lean_int64_to_int`, `lean_scalar_to_int` (the division functions) and
the `lean_box` and `lean_unbox` of the header. -/
def intArithDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) :=
  EmitC.IntArithClight.definitionsIn context (intArithBodies items) (intArithFlags items).1
    (intArithFlags items).2.1 (intArithFlags items).2.2 (intArithScalarToInt items)

/-- The external declarations of `lean_intN_of_big_int` (`EmitC.OfNatClight.intBigFundef` of
`EmitC.OfNatClight.intBigExternal`), one for each kind of `intBigKinds items`. -/
def intBigDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) :=
  (intBigKinds items).mapM fun kind => do
    let identifier ← EmitC.UIntHeaderClight.identifierIn context kind.intBigSymbol
    pure (identifier, Clight.GlobDef.function (EmitC.OfNatClight.intBigFundef kind
      (pointerType context.leanObjectType) (EmitC.OfNatClight.intBigExternal context kind)))

/-- The definitions of the conversions `lean_intN_to_int` of `toIntBodies items` and the
declarations of the large branches `lean_intN_of_big_int` of the conversions of
`ofNatDefinitions` that `lowerTranslationUnit` adds to the definitions of `items`:
`EmitC.IntArithClight.toIntDefinitionsIn` at the flag `toIntInt64ToInt items` (the external
`lean_big_int64_to_int` and the Clight1 `lean_int64_to_int` when no other part of the unit
defines them, then the conversions), then `intBigDefinitions`. A unit with no conversion of
`toIntBodies items` and no kind of `intBigKinds items` gets none, so its lowering is the earlier
one (`CertiLeanTest.Header.LoweringBefore84.headerDefinitions_eq`). -/
def signedDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let toInt ← EmitC.IntArithClight.toIntDefinitionsIn context (toIntBodies items)
    (toIntInt64ToInt items)
  let intBig ← intBigDefinitions context items
  pure (toInt ++ intBig)

/-- The definitions of the `Nat` functions of `natArithBodies items` that `lowerTranslationUnit`
adds to the definitions of `items`: the adapted `lean_is_scalar` (`AdaptedHeader.isScalarFundef`)
at each name of `natArithIsScalarNames items`, then `EmitC.NatArithClight.definitionsIn` of
`natArithBodies items` (for each kind, the external `lean_nat_big_<op>`, for `lean_nat_mul` the
external `lean_nat_overflow_mul`, and the Clight1 body).
The bodies call `lean_is_scalar` and the `lean_unbox`, `lean_box` and `lean_usize_to_nat` of the
header. -/
def natArithDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let isScalar ← (natArithIsScalarNames items).mapM fun name => do
    let identifier ← EmitC.UIntHeaderClight.identifierIn context name
    pure (identifier,
      Clight.GlobDef.function
        (AdaptedHeader.isScalarFundef (pointerType context.leanObjectType)))
  let bodies ← EmitC.NatArithClight.definitionsIn context (natArithBodies items)
  pure (isScalar ++ bodies)

/-- The definitions of `lean_nat_abs` that `lowerTranslationUnit` adds to the definitions of
`items` when `natAbsSelected items`, none otherwise: `EmitC.NatAbsClight.definitionsIn context`
(the external `lean_big_int_to_nat`, the Clight1 `lean_int_to_nat`, then the Clight1
`lean_nat_abs`). The bodies call `lean_is_scalar`, `lean_int_lt` and `lean_int_neg`, which the
comparison `lean_int_lt` of `natCompareBodies items` and the `lean_int_neg` of
`intArithBodies items` define unless `items` defines their names (`selectionDeclarationNames`
lists `EmitC.NatAbsClight.calleeNames` when `natAbsSelected items`), and the `lean_box` and
`lean_inc` of the header. -/
def natAbsDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) :=
  if natAbsSelected items then EmitC.NatAbsClight.definitionsIn context else pure []

/-- The definitions of the exact quotients of `divExactBodies items` that `lowerTranslationUnit`
adds to the definitions of `items`: `EmitC.DivExactClight.definitionsIn` at the flags
`divExactFlags items` (the callees `lean_is_scalar`, `lean_int64_to_int` with
`lean_big_int64_to_int`, and `lean_scalar_to_int` that no earlier part defines, then for each kind
the external slow path and the Clight1 body). The bodies also call the `lean_unbox` and
`lean_box` of the header. -/
def divExactDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) :=
  EmitC.DivExactClight.definitionsIn context (divExactBodies items) (divExactFlags items).1
    (divExactFlags items).2.1 (divExactFlags items).2.2

/--
The header definitions that `lowerTranslationUnit` adds to the lowered definitions of `items`:
the table bodies of `scalarBodies items` (`EmitC.UIntHeaderClight.headerDefinition`), then the
comparison definitions of `natCompareBodies items` (`EmitC.NatCompareClight.definitionsIn`), then
the `ofNat` definitions of `ofNatDefinitions`, then the definitions of the once reads
of `onceDefinitions`, then the `ofBitVec` definitions of `ofBitVecUnitDefinitions`, then the `Int`
definitions of `intArithDefinitions`, then the conversions and declarations of
`signedDefinitions`, then the `Nat` definitions of `natArithDefinitions`, then the definitions of
`lean_nat_abs` of `natAbsDefinitions`, then the exact quotients of `divExactDefinitions`.
-/
def headerDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let bodies ← (scalarBodies items).mapM (EmitC.UIntHeaderClight.headerDefinition context)
  let natBodies ← EmitC.NatCompareClight.definitionsIn context (natCompareBodies items)
  let ofNatBodies ← ofNatDefinitions context items
  let onceBodies ← onceDefinitions context items
  let ofBitVecBodies ← ofBitVecUnitDefinitions context items
  let intArithBodies ← intArithDefinitions context items
  let signedBodies ← signedDefinitions context items
  let natArithBodies ← natArithDefinitions context items
  let natAbsBodies ← natAbsDefinitions context items
  let divExactBodies ← divExactDefinitions context items
  pure (bodies ++ natBodies ++ ofNatBodies ++ onceBodies ++ ofBitVecBodies ++ intArithBodies ++
    signedBodies ++ natArithBodies ++ natAbsBodies ++ divExactBodies)

/-- Every value of a successful `entries.mapM f` satisfies `property` when every successful
`f entry` does. -/
theorem forall_mem_of_mapM_eq_ok {α β : Type} {f : α → Result β} {property : β → Prop}
    (each : ∀ {entry value}, f entry = .ok value → property value) :
    ∀ {entries : List α} {values : List β}, entries.mapM f = .ok values →
      ∀ value ∈ values, property value := by
  intro _ _ built _ member
  obtain ⟨_, _, emitted⟩ := EmitC.Readiness.mapM_ok_exists_input built member
  exact each emitted

/-- Every value in the flattened lists of a successful `entries.mapM f` satisfies `property` when every value of
every successful `f entry` does. -/
theorem forall_mem_flatten_of_mapM_eq_ok {α β : Type} {f : α → Result (List β)} {property : β → Prop}
    (each : ∀ {entry list}, f entry = .ok list → ∀ value ∈ list, property value)
    {entries : List α} {lists : List (List β)} (built : entries.mapM f = .ok lists) :
    ∀ value ∈ lists.flatten, property value := by
  intro value member
  obtain ⟨list, listMember, valueMember⟩ := List.mem_flatten.mp member
  exact forall_mem_of_mapM_eq_ok (property := fun list => ∀ value ∈ list, property value) each built list
    listMember value valueMember

/-- Every definition of a successful `onceDefinitions context items` is a Clight1 once function
under the identifier `ids.once` of its identifiers `ids`: `lean_obj_once`,
`EmitC.OnceHeaderClight.clight1Function ids` for the identifiers
`EmitC.OnceHeaderClight.identifiers context`, or the scalar once read of a kind `kind`,
`EmitC.OnceHeaderClight.clight1TypedFunction ids valueType` for the identifiers
`EmitC.OnceHeaderClight.scalarIdentifiers context kind` and the type `valueType` to which
`kind.surfaceType` lowers. -/
theorem exists_of_mem_onceDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : onceDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    (∃ ids, EmitC.OnceHeaderClight.identifiers context = .ok ids ∧
      entry = (ids.once, .function (.internal (EmitC.OnceHeaderClight.clight1Function ids)))) ∨
    ∃ kind ids valueType, EmitC.OnceHeaderClight.scalarIdentifiers context kind = .ok ids ∧
      ofType context kind.surfaceType = .ok valueType ∧
      entry = (ids.once,
        .function (.internal (EmitC.OnceHeaderClight.clight1TypedFunction ids valueType))) := by
  unfold onceDefinitions at built
  obtain ⟨objectDefinitions, objectBuilt, built⟩ :=
    CertiLean.Tactic.LoweringCases.bind_ok.mp built
  obtain ⟨scalarDefinitions, scalarBuilt, built⟩ :=
    CertiLean.Tactic.LoweringCases.bind_ok.mp built
  cases built
  rcases List.mem_append.mp member with objectMember | scalarMember
  · left
    split at objectBuilt
    · obtain ⟨ids, idsBuilt, objectBuilt⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp objectBuilt
      cases objectBuilt
      exact ⟨ids, idsBuilt, List.mem_singleton.mp objectMember⟩
    · cases objectBuilt
      cases objectMember
  · right
    refine forall_mem_of_mapM_eq_ok
      (property := fun entry => ∃ kind ids valueType,
        EmitC.OnceHeaderClight.scalarIdentifiers context kind = .ok ids ∧
        ofType context kind.surfaceType = .ok valueType ∧
        entry = (ids.once,
          .function (.internal (EmitC.OnceHeaderClight.clight1TypedFunction ids valueType))))
      (fun {kind entry} built => ?_) scalarBuilt entry scalarMember
    unfold scalarOnceDefinition at built
    obtain ⟨ids, idsBuilt, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    obtain ⟨valueType, valueBuilt, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨kind, ids, valueType, idsBuilt, valueBuilt, rfl⟩

/-- A successful `EmitC.UIntHeaderClight.headerDefinition context definition` is a function. -/
theorem exists_of_headerDefinition_eq_ok {context : Context}
    {definition : EmitC.UIntHeaderClight.Definition} {entry : Clight.Ident × Clight.GlobDef}
    (built : EmitC.UIntHeaderClight.headerDefinition context definition = .ok entry) :
    ∃ name function, entry = (name, .function function) := by
  unfold EmitC.UIntHeaderClight.headerDefinition at built
  obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  cases built
  exact ⟨_, _, rfl⟩

/-- Every definition of a successful `EmitC.NatCompareClight.definitionsIn context selected` is
a function. -/
theorem exists_of_mem_natCompareDefinitions {context : Context}
    {selected : List EmitC.NatCompareClight.Comparison}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : EmitC.NatCompareClight.definitionsIn context selected = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  match selected, built with
  | [], built =>
      cases built
      cases member
  | _ :: _, built =>
      unfold EmitC.NatCompareClight.definitionsIn at built
      obtain ⟨isScalar, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
      obtain ⟨scalarToInt, scalarToIntBuilt, built⟩ :=
        CertiLean.Tactic.LoweringCases.bind_ok.mp built
      obtain ⟨lists, listsBuilt, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
      cases built
      revert entry
      simp only [List.forall_mem_cons, List.forall_mem_append]
      refine ⟨⟨_, _, rfl⟩, ?_,
        forall_mem_flatten_of_mapM_eq_ok (fun {comparison list} built => ?_) listsBuilt⟩
      · unfold EmitC.NatCompareClight.scalarToIntDefinitions at scalarToIntBuilt
        split at scalarToIntBuilt
        · obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp scalarToIntBuilt
          obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
          obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
          obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
          cases built
          simp
        · cases scalarToIntBuilt
          simp
      · unfold EmitC.NatCompareClight.comparisonDefinitions at built
        obtain ⟨ids, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
        obtain ⟨dec, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
        cases built
        simp

/-- Every definition of a successful `ofNatDefinitions context items` is a function. -/
theorem exists_of_mem_ofNatDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : ofNatDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold ofNatDefinitions at built
  lowering_cases built with isScalar bodies bigNat intBodies scalarToInt64 ofIntBodies natToInt
  subst built
  revert entry
  simp only [List.forall_mem_append, and_assoc]
  refine ⟨forall_mem_of_mapM_eq_ok (fun {name entry} built => ?_) hisScalar,
    forall_mem_of_mapM_eq_ok (fun {_ _} built => exists_of_headerDefinition_eq_ok built) hbodies,
    forall_mem_of_mapM_eq_ok (fun {_ _} built => ?_) hbigNat,
    forall_mem_of_mapM_eq_ok (fun {_ _} built => exists_of_headerDefinition_eq_ok built) hintBodies,
    forall_mem_of_mapM_eq_ok (fun {_ _} built => exists_of_headerDefinition_eq_ok built)
      hscalarToInt64,
    forall_mem_of_mapM_eq_ok (fun {_ _} built => exists_of_headerDefinition_eq_ok built)
      hofIntBodies, ?_⟩
  · obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨_, _, rfl⟩
  · obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨_, _, rfl⟩
  · unfold natToIntDefinitions at hnatToInt
    split at hnatToInt
    · lowering_cases hnatToInt with ids symbol
      cases hnatToInt
      simp
    · cases hnatToInt
      simp

/-- Every definition of a successful `ofBitVecUnitDefinitions context items` is a function. -/
theorem exists_of_mem_ofBitVecUnitDefinitions {context : Context}
    {items : List Surface.ExternalItem} {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : ofBitVecUnitDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold ofBitVecUnitDefinitions at built
  obtain ⟨bodies, bodiesBuilt, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  have body : ∀ entry ∈ bodies, ∃ name function, entry = (name, .function function) :=
    forall_mem_of_mapM_eq_ok (fun {_ _} built => exists_of_headerDefinition_eq_ok built) bodiesBuilt
  split at built
  · obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact List.forall_mem_append.2 ⟨body, by simp⟩ _ member
  · cases built
    exact body entry member

/-- Every definition of a successful `intArithDefinitions context items` is a function. -/
theorem exists_of_mem_intArithDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : intArithDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold intArithDefinitions at built
  generalize intArithBodies items = selected at built
  generalize (intArithFlags items).1 = isScalar at built
  generalize (intArithFlags items).2.1 = scalarToInt64 at built
  generalize (intArithFlags items).2.2 = int64ToInt at built
  generalize intArithScalarToInt items = scalarToInt at built
  cases selected with
  | nil =>
    cases built
    cases member
  | cons kind rest =>
  unfold EmitC.IntArithClight.definitionsIn at built
  obtain ⟨ids, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  obtain ⟨scalarToInt64Body, hscalarToInt64Body, built⟩ :=
    CertiLean.Tactic.LoweringCases.bind_ok.mp built
  obtain ⟨bodies, hbodies, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  cases built
  revert entry
  simp only [List.forall_mem_append]
  refine ⟨?_, forall_mem_flatten_of_mapM_eq_ok (fun {kind list} built => ?_) hbodies⟩
  · unfold EmitC.IntArithClight.scalarToInt64Definitions at hscalarToInt64Body
    split at hscalarToInt64Body
    · obtain ⟨header, headerBuilt, rfl⟩ :=
        CertiLean.Tactic.LoweringCases.map_ok.mp hscalarToInt64Body
      obtain ⟨_, _, rfl⟩ := exists_of_headerDefinition_eq_ok headerBuilt
      simp [or_imp, forall_and]
    · cases hscalarToInt64Body
      simp [or_imp, forall_and]
  · unfold EmitC.IntArithClight.kindDefinitions at built
    lowering_cases built with symbol big
    cases built
    simp

/-- Every definition of a successful `signedDefinitions context items` is a function. -/
theorem exists_of_mem_signedDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : signedDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold signedDefinitions at built
  lowering_cases built with toInt intBig
  subst built
  revert entry
  simp only [List.forall_mem_append]
  refine ⟨?_, ?_⟩
  · generalize toIntBodies items = selected at htoInt
    generalize toIntInt64ToInt items = int64ToInt at htoInt
    cases selected with
    | nil =>
      cases htoInt
      simp
    | cons signed rest =>
    unfold EmitC.IntArithClight.toIntDefinitionsIn at htoInt
    obtain ⟨ids, -, htoInt⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp htoInt
    obtain ⟨bodies, hbodies, htoInt⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp htoInt
    cases htoInt
    refine List.forall_mem_append.2 ⟨by simp [or_imp, forall_and],
      forall_mem_of_mapM_eq_ok (fun {signed entry} built => ?_) hbodies⟩
    unfold EmitC.IntArithClight.toIntDefinition at built
    lowering_cases built with symbol arg
    cases built
    exact ⟨_, _, rfl⟩
  · unfold intBigDefinitions at hintBig
    refine forall_mem_of_mapM_eq_ok (fun {kind entry} built => ?_) hintBig
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨_, _, rfl⟩

/-- Every definition of a successful `natArithDefinitions context items` is a function. -/
theorem exists_of_mem_natArithDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : natArithDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold natArithDefinitions at built
  lowering_cases built with isScalar bodies
  subst built
  revert entry
  simp only [List.forall_mem_append]
  refine ⟨forall_mem_of_mapM_eq_ok (fun {name entry} built => ?_) hisScalar, ?_⟩
  · obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨_, _, rfl⟩
  unfold EmitC.NatArithClight.definitionsIn at hbodies
  obtain ⟨lists, hlists, hbodies⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hbodies
  cases hbodies
  refine forall_mem_flatten_of_mapM_eq_ok (fun {kind list} built => ?_) hlists
  unfold EmitC.NatArithClight.kindDefinitions at built
  lowering_cases built with symbol big function overflow
  cases built
  cases kind
  case mul =>
    unfold EmitC.NatArithClight.Kind.overflowDefinitions at hoverflow
    lowering_cases hoverflow with overflowIdentifier
    subst hoverflow
    simp
  all_goals
    cases hoverflow
    simp

/-- Every definition of a successful `natAbsDefinitions context items` is a function. -/
theorem exists_of_mem_natAbsDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : natAbsDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold natAbsDefinitions at built
  split at built
  · unfold EmitC.NatAbsClight.definitionsIn at built
    lowering_cases built with ids natAbs
    cases built
    revert entry
    simp
  · cases built
    cases member

/-- Every definition of a successful `divExactDefinitions context items` is a function. -/
theorem exists_of_mem_divExactDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : divExactDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold divExactDefinitions at built
  generalize divExactBodies items = selected at built
  generalize (divExactFlags items).1 = isScalar at built
  generalize (divExactFlags items).2.1 = int64ToInt at built
  generalize (divExactFlags items).2.2 = scalarToInt at built
  cases selected with
  | nil =>
    cases built
    cases member
  | cons kind rest =>
  unfold EmitC.DivExactClight.definitionsIn at built
  obtain ⟨ids, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  obtain ⟨bodies, hbodies, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  cases built
  revert entry
  simp only [List.forall_mem_append]
  refine ⟨by simp [or_imp, forall_and],
    forall_mem_flatten_of_mapM_eq_ok (fun {kind list} built => ?_) hbodies⟩
  unfold EmitC.DivExactClight.kindDefinitions at built
  lowering_cases built with symbol big function
  cases built
  simp

/-- Every definition of a successful `headerDefinitions context items` is a function. -/
theorem exists_of_mem_headerDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : headerDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold headerDefinitions at built
  lowering_cases built with bodies natBodies ofNatBodies onceBodies ofBitVecBodies intArithBodies
    signedBodies natArithBodies natAbsBodies divExactBodies
  subst built
  revert entry
  simp only [List.forall_mem_append, and_assoc]
  refine ⟨fun _ member => ?_, fun _ => exists_of_mem_natCompareDefinitions hnatBodies,
    fun _ => exists_of_mem_ofNatDefinitions hofNatBodies, fun _ member => ?_,
    fun _ => exists_of_mem_ofBitVecUnitDefinitions hofBitVecBodies,
    fun _ => exists_of_mem_intArithDefinitions hintArithBodies,
    fun _ => exists_of_mem_signedDefinitions hsignedBodies,
    fun _ => exists_of_mem_natArithDefinitions hnatArithBodies,
    fun _ => exists_of_mem_natAbsDefinitions hnatAbsBodies,
    fun _ => exists_of_mem_divExactDefinitions hdivExactBodies⟩
  · obtain ⟨_, _, _, _, rfl⟩ :=
      EmitC.UIntHeaderClight.exists_of_mem_mapM_headerDefinition hbodies member
    exact ⟨_, _, rfl⟩
  · rcases exists_of_mem_onceDefinitions honceBodies member with
      ⟨_, -, rfl⟩ | ⟨_, _, _, -, -, rfl⟩ <;>
      exact ⟨_, _, rfl⟩

/-- The result of lowering a list of translation-unit items (`lowerItems`) or a whole translation unit
(`lowerTranslationUnit`, which reverses the public names): the Clight definitions, the identifiers with public linkage,
the final string table, and the string globals. -/
structure LoweredTranslationUnit where
  definitions : List (Clight.Ident × Clight.GlobDef)
  publicNames : List Clight.Ident
  stringTable : StringTable
  stringGlobals : List (Clight.Ident × Clight.GlobDef)

/--
Evidence that one Surface-C function definition was lowered at its exact
string-table position and occurs as an internal function in a Clight
definition list.
-/
def LoweredFunctionDefinitionMember
    (context : Context)
    (definition : Surface.FunctionDefinition)
    (definitions : List (Clight.Ident × Clight.GlobDef)) : Prop :=
  ∃ identifier : Clight.Ident,
    ∃ inputStringTable : StringTable,
      ∃ loweredFunction : LoweredFunction,
        context.identifier definition.name = some identifier ∧
        lowerFunction context definition inputStringTable =
          .ok loweredFunction ∧
        (identifier,
          .function (.internal loweredFunction.function)) ∈
            definitions

/-- When the function body does not depend on the incoming string table, the occurrence in
the lowered definitions has exactly the specified identifier and body. -/
theorem LoweredFunctionDefinitionMember.function_mem {context : Context}
    {definition : Surface.FunctionDefinition} {definitions : List (Clight.Ident × Clight.GlobDef)}
    (member : LoweredFunctionDefinitionMember context definition definitions)
    {identifier : Clight.Ident} {function : Clight.Function}
    (identified : context.identifier definition.name = some identifier)
    (body : ∀ table, (lowerFunction context definition table).map LoweredFunction.function = .ok function) :
    (identifier, .function (.internal function)) ∈ definitions := by
  obtain ⟨actual, table, lowered, name_eq, lowered_eq, present⟩ := member
  cases Option.some.inj (name_eq.symm.trans identified)
  have atTable := body table
  rw [lowered_eq] at atTable
  exact (Except.ok.inj atTable) ▸ present

/--
Evidence that an unshadowed Surface-C declaration occurs in the Clight definition list at its
exact lowering, including an internal function inherited from a header prototype.
-/
def LoweredFunctionDeclarationMember
    (context : Context)
    (declaration : Surface.FunctionDeclaration)
    (definitions : List (Clight.Ident × Clight.GlobDef)) : Prop :=
  ∃ loweredDefinition : Clight.Ident × Clight.GlobDef,
    lowerFunctionDeclaration context declaration =
      .ok loweredDefinition ∧
    loweredDefinition ∈ definitions

/--
Evidence that one Surface-C global definition was lowered to its exact Clight
global definition and occurs in a Clight definition list.
-/
def LoweredGlobalDefinitionMember
    (context : Context)
    (definition : Surface.GlobalDefinition)
    (definitions : List (Clight.Ident × Clight.GlobDef)) : Prop :=
  ∃ loweredDefinition : Clight.Ident × Clight.GlobDef,
    lowerGlobalDefinition context definition =
      .ok loweredDefinition ∧
    loweredDefinition ∈ definitions

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- `redeclares` and `lowerItems` compare strings by their UTF-8 bytes (`Utf8.decEq`, which is
`instDecidableEqString` by `Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide
`String.decEq`. -/

/--
Whether `items` declares the function of `declaration` again with the same declaration. Lean
4.37's EmitC prints one declaration for each Lean declaration that the module uses, and two
Lean declarations may name one C function (`Array.mkEmpty` and `Array.emptyWithCapacity` are
both `lean_mk_empty_array_with_capacity`); C makes the declarations of one name with external
linkage one function (C11 6.2.2:2), as `clightgen` does.
-/
def redeclares (items : List Surface.ExternalItem)
    (declaration : Surface.FunctionDeclaration) : Bool :=
  items.any fun
    | .functionDeclaration later =>
        later.name == declaration.name && decide (later = declaration)
    | _ => false

/-- A function declaration that `items` declares again is an item of `items`. -/
theorem mem_of_redeclares {items : List Surface.ExternalItem}
    {declaration : Surface.FunctionDeclaration}
    (redeclared : redeclares items declaration = true) :
    .functionDeclaration declaration ∈ items := by
  obtain ⟨item, member, same⟩ := List.any_eq_true.mp redeclared
  cases item with
  | functionDeclaration later =>
      have later_eq : later = declaration := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at same
        exact same.2
      subst later_eq
      exact member
  | _ => simp at same

/--
Lower the items of a translation unit. A function declaration whose name `definedFunctions`
contains, or which a later item declares again (`redeclares`), lowers to no definition.
-/
def lowerItems (context : Context)
    (definedFunctions : List String)
    (items : List Surface.ExternalItem)
    (stringTable : StringTable) :
    Result LoweredTranslationUnit := do
  match items with
  | [] =>
      pure {
        definitions := []
        publicNames := []
        stringTable := stringTable
        stringGlobals := []
      }
  | .functionDeclaration declaration :: items =>
      let tail ←
        lowerItems context definedFunctions items stringTable
      if definedFunctions.contains declaration.name || redeclares items declaration then
        pure tail
      else
        let definition ←
          lowerFunctionDeclaration context declaration
        pure {
          definitions := definition :: tail.definitions
          publicNames :=
            if linkageIsPublic declaration.linkage then
              definition.1 :: tail.publicNames
            else
              tail.publicNames
          stringTable := tail.stringTable
          stringGlobals := tail.stringGlobals
        }
  | .functionDefinition definition :: items =>
      let lowered ← lowerFunction context definition stringTable
      let tail ←
        lowerItems context definedFunctions items lowered.stringTable
      let identifier ←
        match context.identifier definition.name with
        | some identifier => pure identifier
        | none => throw (.missingIdentifier definition.name)
      pure {
        definitions :=
          (identifier, .function (.internal lowered.function)) ::
            tail.definitions
        publicNames :=
          if linkageIsPublic definition.linkage then
            identifier :: tail.publicNames
          else
            tail.publicNames
        stringTable := tail.stringTable
        stringGlobals :=
          lowered.stringGlobals ++ tail.stringGlobals
      }
  | .globalDefinition definition :: items =>
      let lowered ← lowerGlobalDefinition context definition
      let tail ←
        lowerItems context definedFunctions items stringTable
      pure {
        definitions := lowered :: tail.definitions
        publicNames :=
          if linkageIsPublic definition.linkage then
            lowered.1 :: tail.publicNames
          else
            tail.publicNames
        stringTable := tail.stringTable
        stringGlobals := tail.stringGlobals
      }
  | _ :: _ =>
      throw .unsupportedExternalItem

end ByteComparisons

/--
One step of `lowerItems`: the lowering `lowered` of `head :: rest` from `stringTable`, given the
lowering `tail` of `rest` from `tailTable`. A function declaration that the unit defines or that
`rest` declares again adds nothing (`skip`); any other declaration, function definition or global
definition adds its exact Clight definition in front of the definitions of `tail`. Only a function
definition changes the string table its successor starts from and adds string globals.
-/
inductive ItemStep (context : Context) (definedFunctions : List String) (stringTable : StringTable) :
    Surface.ExternalItem → List Surface.ExternalItem → StringTable → LoweredTranslationUnit →
      LoweredTranslationUnit → Prop
  | skip {declaration : Surface.FunctionDeclaration} {rest : List Surface.ExternalItem}
      {tail : LoweredTranslationUnit}
      (skipped :
        .functionDeclaration declaration ∈ rest ∨ definedFunctions.contains declaration.name = true) :
      ItemStep context definedFunctions stringTable (.functionDeclaration declaration) rest
        stringTable tail tail
  | declaration {declaration : Surface.FunctionDeclaration} {rest : List Surface.ExternalItem}
      {tail : LoweredTranslationUnit} {definition : Clight.Ident × Clight.GlobDef}
      (lowering : lowerFunctionDeclaration context declaration = .ok definition) :
      ItemStep context definedFunctions stringTable (.functionDeclaration declaration) rest
        stringTable tail {
          definitions := definition :: tail.definitions
          publicNames :=
            if linkageIsPublic declaration.linkage then definition.1 :: tail.publicNames
            else tail.publicNames
          stringTable := tail.stringTable
          stringGlobals := tail.stringGlobals }
  | function {definition : Surface.FunctionDefinition} {rest : List Surface.ExternalItem}
      {tail : LoweredTranslationUnit} {identifier : Clight.Ident} {loweredFunction : LoweredFunction}
      (identifier_eq : context.identifier definition.name = some identifier)
      (lowering : lowerFunction context definition stringTable = .ok loweredFunction) :
      ItemStep context definedFunctions stringTable (.functionDefinition definition) rest
        loweredFunction.stringTable tail {
          definitions := (identifier, .function (.internal loweredFunction.function)) :: tail.definitions
          publicNames :=
            if linkageIsPublic definition.linkage then identifier :: tail.publicNames
            else tail.publicNames
          stringTable := tail.stringTable
          stringGlobals := loweredFunction.stringGlobals ++ tail.stringGlobals }
  | global {definition : Surface.GlobalDefinition} {rest : List Surface.ExternalItem}
      {tail : LoweredTranslationUnit} {global : Clight.Ident × Clight.GlobDef}
      (lowering : lowerGlobalDefinition context definition = .ok global) :
      ItemStep context definedFunctions stringTable (.globalDefinition definition) rest
        stringTable tail {
          definitions := global :: tail.definitions
          publicNames :=
            if linkageIsPublic definition.linkage then global.1 :: tail.publicNames
            else tail.publicNames
          stringTable := tail.stringTable
          stringGlobals := tail.stringGlobals }

namespace ItemStep

variable {context : Context} {definedFunctions : List String} {stringTable tailTable : StringTable}
  {head : Surface.ExternalItem} {rest : List Surface.ExternalItem}
  {tail lowered : LoweredTranslationUnit}

/-- Every definition of the lowering of the rest is a definition of the lowering of the whole list. -/
theorem mem (step : ItemStep context definedFunctions stringTable head rest tailTable tail lowered)
    {definition : Clight.Ident × Clight.GlobDef} (member : definition ∈ tail.definitions) :
    definition ∈ lowered.definitions := by
  cases step with
  | skip => exact member
  | _ => exact List.mem_cons_of_mem _ member

/-- A step ends at the string table of the lowering of the rest. -/
theorem stringTable_eq
    (step : ItemStep context definedFunctions stringTable head rest tailTable tail lowered) :
    lowered.stringTable = tail.stringTable := by
  cases step <;> rfl

end ItemStep

/--
Induction over a successful `lowerItems`: a property of the items, the input string table and the
lowering holds when it holds for the empty list and passes from the lowering of the rest to the
lowering of the whole list across every `ItemStep`.
-/
theorem lowerItems_induction {context : Context} {definedFunctions : List String}
    (motive : List Surface.ExternalItem → StringTable → LoweredTranslationUnit → Prop)
    (nil :
      ∀ stringTable, motive [] stringTable
        { definitions := [], publicNames := [], stringTable := stringTable, stringGlobals := [] })
    (cons :
      ∀ {head : Surface.ExternalItem} {rest : List Surface.ExternalItem}
        {stringTable tailTable : StringTable} {tail lowered : LoweredTranslationUnit},
        lowerItems context definedFunctions rest tailTable = .ok tail →
        motive rest tailTable tail →
        ItemStep context definedFunctions stringTable head rest tailTable tail lowered →
        motive (head :: rest) stringTable lowered)
    {items : List Surface.ExternalItem} {stringTable : StringTable}
    {lowered : LoweredTranslationUnit}
    (lowering : lowerItems context definedFunctions items stringTable = .ok lowered) :
    motive items stringTable lowered := by
  induction items generalizing stringTable lowered with
  | nil =>
      unfold lowerItems at lowering
      injection lowering with lowered_eq
      subst lowered
      exact nil stringTable
  | cons head rest inductionHypothesis =>
      cases head with
      | functionDeclaration declaration =>
          lowering_cases lowering [lowerItems] with tail skipped definition
          · subst lowered
            rw [CertiLean.EmitC.Utf8.beq_eq, Bool.or_eq_true] at hskipped
            exact cons htail (inductionHypothesis htail)
              (.skip (hskipped.symm.imp mem_of_redeclares id))
          · subst lowered
            exact cons htail (inductionHypothesis htail) (.declaration hdefinition)
      | functionDefinition definition =>
          lowering_cases lowering [lowerItems] with loweredFunction tail identifier
          subst lowered
          exact cons htail (inductionHypothesis htail) (.function hidentifier hloweredFunction)
      | globalDefinition definition =>
          lowering_cases lowering [lowerItems] with global tail
          subst lowered
          exact cons htail (inductionHypothesis htail) (.global hglobal)
      | _ =>
          unfold lowerItems at lowering
          cases lowering

/--
Successful translation-unit item lowering preserves every Surface-C function
definition as an exact internal Clight function definition, lowered from some input string
table, and relates that occurrence's output string table to the final one by every relation
`Final` that holds between the input and the output table of each successful item lowering
(`tailFinal`).
-/
theorem lowerItems_functionDefinition_mem
    (context : Context)
    (definedFunctions : List String)
    (Final : StringTable → StringTable → Prop)
    (tailFinal :
      ∀ {items : List Surface.ExternalItem} {stringTable : StringTable}
        {lowered : LoweredTranslationUnit},
        lowerItems context definedFunctions items stringTable = .ok lowered →
          Final stringTable lowered.stringTable)
    {items : List Surface.ExternalItem}
    {definition : Surface.FunctionDefinition}
    {stringTable : StringTable}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .functionDefinition definition ∈ items)
    (lowering :
      lowerItems context definedFunctions items stringTable =
        .ok lowered) :
    ∃ identifier : Clight.Ident,
      ∃ inputStringTable : StringTable,
        ∃ loweredFunction : LoweredFunction,
          context.identifier definition.name = some identifier ∧
          lowerFunction context definition inputStringTable =
            .ok loweredFunction ∧
          (identifier,
            .function (.internal loweredFunction.function)) ∈ lowered.definitions ∧
          Final loweredFunction.stringTable lowered.stringTable := by
  refine lowerItems_induction (motive := fun items stringTable lowered =>
      .functionDefinition definition ∈ items →
        ∃ identifier : Clight.Ident, ∃ inputStringTable : StringTable,
          ∃ loweredFunction : LoweredFunction,
            context.identifier definition.name = some identifier ∧
            lowerFunction context definition inputStringTable = .ok loweredFunction ∧
            (identifier, .function (.internal loweredFunction.function)) ∈ lowered.definitions ∧
            Final loweredFunction.stringTable lowered.stringTable)
    (fun _ member => by simp at member) ?_ lowering itemMember
  intro head rest _ _ tail _ tailLowering inductionHypothesis step member
  rcases List.mem_cons.mp member with rfl | tailMember
  · cases step with
    | function identifier_eq functionLowering =>
        exact ⟨_, _, _, identifier_eq, functionLowering, List.mem_cons_self,
          tailFinal (lowered := tail) tailLowering⟩
  · obtain ⟨identifier, inputStringTable, loweredFunction, identifier_eq, functionLowering,
        member, final⟩ := inductionHypothesis tailMember
    exact ⟨identifier, inputStringTable, loweredFunction, identifier_eq, functionLowering,
      step.mem member, step.stringTable_eq ▸ final⟩

/--
Successful item lowering preserves every function declaration whose name is
not also defined by the same translation unit.
-/
theorem lowerItems_functionDeclaration_mem
    (context : Context)
    (definedFunctions : List String)
    {items : List Surface.ExternalItem}
    {declaration : Surface.FunctionDeclaration}
    {stringTable : StringTable}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .functionDeclaration declaration ∈ items)
    (notDefined :
      definedFunctions.contains declaration.name = false)
    (lowering :
      lowerItems context definedFunctions items stringTable =
        .ok lowered) :
    LoweredFunctionDeclarationMember
      context declaration lowered.definitions := by
  refine lowerItems_induction (motive := fun items _ lowered =>
      .functionDeclaration declaration ∈ items →
        LoweredFunctionDeclarationMember context declaration lowered.definitions)
    (fun _ member => by simp at member) ?_ lowering itemMember
  intro head rest _ _ tail _ _ inductionHypothesis step member
  rcases List.mem_cons.mp member with rfl | tailMember
  · cases step with
    | skip skipped =>
        exact inductionHypothesis (skipped.resolve_right (by rw [notDefined]; decide))
    | declaration declarationLowering =>
        exact ⟨_, declarationLowering, List.mem_cons_self⟩
  · obtain ⟨loweredDefinition, definition_eq, member⟩ := inductionHypothesis tailMember
    exact ⟨loweredDefinition, definition_eq, step.mem member⟩

/--
Successful item lowering preserves every Surface-C global definition as its
exact Clight global occurrence.
-/
theorem lowerItems_globalDefinition_mem
    (context : Context)
    (definedFunctions : List String)
    {items : List Surface.ExternalItem}
    {definition : Surface.GlobalDefinition}
    {stringTable : StringTable}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .globalDefinition definition ∈ items)
    (lowering :
      lowerItems context definedFunctions items stringTable =
        .ok lowered) :
    LoweredGlobalDefinitionMember
      context definition lowered.definitions := by
  refine lowerItems_induction (motive := fun items _ lowered =>
      .globalDefinition definition ∈ items →
        LoweredGlobalDefinitionMember context definition lowered.definitions)
    (fun _ member => by simp at member) ?_ lowering itemMember
  intro head rest _ _ tail _ _ inductionHypothesis step member
  rcases List.mem_cons.mp member with rfl | tailMember
  · cases step with
    | global globalLowering => exact ⟨_, globalLowering, List.mem_cons_self⟩
  · obtain ⟨loweredDefinition, definition_eq, member⟩ := inductionHypothesis tailMember
    exact ⟨loweredDefinition, definition_eq, step.mem member⟩

/-- The identifiers whose addresses the initializers of the variables of `definitions` take. -/
def initializerAddresses (definitions : List (Clight.Ident × Clight.GlobDef)) :
    List Clight.Ident :=
  definitions.flatMap fun
    | (_, .variable globalVariable) =>
        globalVariable.initializers.filterMap fun
          | .addressOf identifier _ => some identifier
          | _ => none
    | _ => []

/--
The identifiers of `initializerAddresses definitions` that name no definition of `definitions`.
Identifiers are compared by their numbers `Clight.Positive.number`, which the kernel compares in one step once both
numbers are literals. Each address is looked up in one leaf of the trie `KeyTrie.ofNumbers` of the numbers of the
definitions, so the check is linear in the definitions and the addresses. The decidable equality of `Clight.Positive`
would walk the bits of both identifiers on every comparison. The compiled code runs `unresolvedAddressesByBits` in
place of it.
-/
def unresolvedAddresses (definitions : List (Clight.Ident × Clight.GlobDef)) :
    List Clight.Ident :=
  let defined := KeyTrie.ofNumbers (definitions.map fun definition => definition.1.number)
  (initializerAddresses definitions).filter fun identifier => !defined.hasNumber identifier.number

/--
`unresolvedAddresses` with the identifiers compared by their constructors (`List.contains` with the
decidable equality of `Clight.Positive`), which the compiled code runs in place of
`unresolvedAddresses` (`unresolvedAddresses_eq_unresolvedAddressesByBits`, `@[csimp]`): compiled
code does not share the numbers of the definitions between the addresses, so `unresolvedAddresses`
would build the number of every definition again for every address, where a comparison by
constructors stops at the first bit where the two identifiers differ. The kernel evaluates
`unresolvedAddresses`.
-/
def unresolvedAddressesByBits (definitions : List (Clight.Ident × Clight.GlobDef)) :
    List Clight.Ident :=
  (initializerAddresses definitions).filter fun identifier =>
    !(definitions.map Prod.fst).contains identifier

/-- The number of `identifier` is a key of the numbers of `definitions` exactly when `identifier` is the identifier of
a definition of `definitions` (`Clight.Positive.toNat_injective`). -/
theorem lookup_numbers_isNone (definitions : List (Clight.Ident × Clight.GlobDef))
    (identifier : Clight.Ident) :
    ((definitions.map fun definition => (definition.1.toNat, ())).lookup identifier.toNat).isNone =
      !(definitions.map Prod.fst).contains identifier := by
  induction definitions with
  | nil => rfl
  | cons definition definitions inductionHypothesis =>
      have same : (identifier.toNat == definition.1.toNat) = (identifier == definition.1) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun numbers => Clight.Positive.toNat_injective numbers, congrArg Clight.Positive.toNat⟩
      simp only [List.map_cons, List.lookup, List.contains_cons, same]
      cases identifier == definition.1
      · exact inductionHypothesis
      · rfl

/-- `unresolvedAddresses` is `unresolvedAddressesByBits`: the trie lookup is the membership in the list of numbers
(`KeyTrie.hasNumber_ofNumbers`), `Clight.Positive.number` is `Clight.Positive.toNat`
(`Clight.Positive.number_eq_toNat`), and `Clight.Positive.toNat` is injective (`lookup_numbers_isNone`). -/
@[csimp] theorem unresolvedAddresses_eq_unresolvedAddressesByBits :
    @unresolvedAddresses = @unresolvedAddressesByBits := by
  funext definitions
  dsimp only [unresolvedAddresses, unresolvedAddressesByBits]
  rw [Clight.Positive.number_eq_toNat]
  congr 1
  funext identifier
  rw [KeyTrie.hasNumber_ofNumbers, ← KeyTrie.isSome_lookup_unitEntries, List.map_map]
  exact (Option.not_isSome _).trans (lookup_numbers_isNone definitions identifier)

/--
When `unresolvedAddresses definitions` is empty, every identifier whose address an initializer
of a variable of `definitions` takes names a definition of `definitions`.
-/
theorem mem_map_fst_of_unresolvedAddresses_eq_nil
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (resolved : unresolvedAddresses definitions = [])
    {name : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    (member : (name, .variable globalVariable) ∈ definitions)
    {identifier : Clight.Ident} {offset : Int}
    (addressMember : .addressOf identifier offset ∈ globalVariable.initializers) :
    identifier ∈ definitions.map Prod.fst := by
  have inAddresses : identifier ∈ initializerAddresses definitions :=
    List.mem_flatMap.mpr
      ⟨_, member, List.mem_filterMap.mpr ⟨.addressOf identifier offset, addressMember, rfl⟩⟩
  by_cases defined : identifier ∈ definitions.map Prod.fst
  · exact defined
  · have unresolved : identifier ∈ unresolvedAddresses definitions := by
      rw [unresolvedAddresses_eq_unresolvedAddressesByBits]
      refine List.mem_filter.mpr ⟨inAddresses, ?_⟩
      rw [Bool.not_eq_true']
      cases contained : (definitions.map Prod.fst).contains identifier
      · rfl
      · exact absurd (List.contains_iff_mem.mp contained) defined
    rw [resolved] at unresolved
    exact absurd unresolved List.not_mem_nil

/--
Lower the declaration-and-definition portion of a preprocessed translation
unit. A prototype of a function in `definedFunctionNames unit.items` (a
function of the unit, of `headerFunctionNames` or of the header definitions) lowers to no
external function; the header definitions `headerDefinitions context unit.items` come first.
Lowering fails with `Error.unresolvedAddress` unless every address that an initializer
of a lowered variable takes names a lowered definition (`unresolvedAddresses` is empty). Header
declarations, composite definitions, CompCert helper externs, and the final
string-global ordering are retained as explicit program-boundary obligations.
-/
def lowerTranslationUnit (context : Context)
    (unit : Surface.TranslationUnit) :
    Result LoweredTranslationUnit := do
  checkHeaderRedeclarations context unit.items
  let lowered ←
    lowerItems context
      (definedFunctionNames unit.items) unit.items {}
  let bodies ← headerDefinitions context unit.items
  match unresolvedAddresses lowered.definitions with
  | [] =>
      pure {
        definitions := bodies ++ lowered.definitions
        publicNames := lowered.publicNames.reverse
        stringTable := lowered.stringTable
        stringGlobals := lowered.stringGlobals
      }
  | identifiers => throw (.unresolvedAddress identifiers)

/--
A successful lowering of a translation unit is the packaged result of `lowerItems` on its items,
whose definitions take no unresolved address, after the header definitions `bodies`
(`headerDefinitions`).
-/
theorem lowerTranslationUnit_eq_ok {context : Context} {unit : Surface.TranslationUnit}
    {lowered : LoweredTranslationUnit}
    (lowering : lowerTranslationUnit context unit = .ok lowered) :
    ∃ items bodies,
      lowerItems context (definedFunctionNames unit.items) unit.items {} = .ok items ∧
      headerDefinitions context unit.items = .ok bodies ∧
      unresolvedAddresses items.definitions = [] ∧
      lowered = {
        definitions := bodies ++ items.definitions
        publicNames := items.publicNames.reverse
        stringTable := items.stringTable
        stringGlobals := items.stringGlobals
      } := by
  lowering_cases lowering [lowerTranslationUnit] with checked items bodies addresses
  exact ⟨items, bodies, hitems, hbodies, haddresses, lowering.symm⟩

/--
Every identifier whose address an initializer of a variable of a successfully lowered translation
unit takes names a definition of the unit.
-/
theorem lowerTranslationUnit_addressesResolved {context : Context}
    {unit : Surface.TranslationUnit} {lowered : LoweredTranslationUnit}
    (lowering : lowerTranslationUnit context unit = .ok lowered)
    {name : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    (member : (name, .variable globalVariable) ∈ lowered.definitions)
    {identifier : Clight.Ident} {offset : Int}
    (addressMember : .addressOf identifier offset ∈ globalVariable.initializers) :
    identifier ∈ lowered.definitions.map Prod.fst := by
  obtain ⟨items, bodies, -, bodiesLowering, resolved, rfl⟩ := lowerTranslationUnit_eq_ok lowering
  rcases List.mem_append.mp member with bodyMember | itemMember
  · obtain ⟨_, _, body_eq⟩ := exists_of_mem_headerDefinitions bodiesLowering bodyMember
    cases body_eq
  · exact List.mem_map.mpr (by
      obtain ⟨definition, definitionMember, rfl⟩ := List.mem_map.mp
        (mem_map_fst_of_unresolvedAddresses_eq_nil resolved itemMember addressMember)
      exact ⟨definition, List.mem_append_right _ definitionMember, rfl⟩)

/--
Successful lowering of a complete generated-C translation unit preserves each
function item as an exact internal Clight definition.
-/
theorem lowerTranslationUnit_functionDefinition_mem
    (context : Context)
    {unit : Surface.TranslationUnit}
    {definition : Surface.FunctionDefinition}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .functionDefinition definition ∈ unit.items)
    (lowering :
      lowerTranslationUnit context unit = .ok lowered) :
    LoweredFunctionDefinitionMember
      context definition lowered.definitions := by
  obtain ⟨loweredItems, bodies, itemsLowering, -, -, rfl⟩ :=
    lowerTranslationUnit_eq_ok lowering
  obtain ⟨identifier, inputStringTable, loweredFunction, identifier_eq, function_eq, member, -⟩ :=
    lowerItems_functionDefinition_mem context
      (definedFunctionNames unit.items) (fun _ _ => True) (fun _ => trivial)
      itemMember itemsLowering
  exact ⟨identifier, inputStringTable, loweredFunction, identifier_eq, function_eq,
    List.mem_append_right _ member⟩

/--
Successful lowering of a complete generated-C translation unit preserves each
function declaration whose name is not in `definedFunctionNames unit.items`
at its exact Clight definition, internal when the declaration inherits its header definition.
-/
theorem lowerTranslationUnit_functionDeclaration_mem
    (context : Context)
    {unit : Surface.TranslationUnit}
    {declaration : Surface.FunctionDeclaration}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .functionDeclaration declaration ∈ unit.items)
    (notDefined :
      (definedFunctionNames unit.items).contains declaration.name =
        false)
    (lowering :
      lowerTranslationUnit context unit = .ok lowered) :
    LoweredFunctionDeclarationMember
      context declaration lowered.definitions := by
  obtain ⟨loweredItems, bodies, itemsLowering, -, -, rfl⟩ :=
    lowerTranslationUnit_eq_ok lowering
  obtain ⟨loweredDefinition, definition_eq, member⟩ :=
    lowerItems_functionDeclaration_mem context
      (definedFunctionNames unit.items)
      itemMember notDefined itemsLowering
  exact ⟨loweredDefinition, definition_eq, List.mem_append_right _ member⟩

/--
Successful lowering of a complete generated-C translation unit preserves each
global item as its exact Clight global definition.
-/
theorem lowerTranslationUnit_globalDefinition_mem
    (context : Context)
    {unit : Surface.TranslationUnit}
    {definition : Surface.GlobalDefinition}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .globalDefinition definition ∈ unit.items)
    (lowering :
      lowerTranslationUnit context unit = .ok lowered) :
    LoweredGlobalDefinitionMember
      context definition lowered.definitions := by
  obtain ⟨loweredItems, bodies, itemsLowering, -, -, rfl⟩ :=
    lowerTranslationUnit_eq_ok lowering
  obtain ⟨loweredDefinition, definition_eq, member⟩ :=
    lowerItems_globalDefinition_mem context
      (definedFunctionNames unit.items)
      itemMember itemsLowering
  exact ⟨loweredDefinition, definition_eq, List.mem_append_right _ member⟩

end CertiLean.EmitC.ToClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the `else_eq`
lemmas below. -/
attribute [local simp] CertiLean.EmitC.ToClight.lowerFunctionDeclaration._sparseCasesOn_1.else_eq
