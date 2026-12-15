/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.Inline.DecDefinitions
import CertiLean.Runtime.Header.OnceClight1
import CertiLean.ToClight.Parameters
import CertiLean.ToClight.SelectionBytes

/-!
# Lowering of functions and translation units

The top level of the Surface-C to Clight lowering. `addParameter` (`ToClight.Parameters`)
lowers a named parameter into a local binding, with the lemmas on the parameter list that
`lowerFunction` uses. `lowerFunction` produces a `LoweredFunction` with its string table and string globals,
`lowerFunctionDeclaration` an external function, and `lowerGlobalDefinition` a global.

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

/-- The result of lowering one Surface-C function definition: the Clight function, the string table after its body, and
the string globals of the string literals it introduced. -/
structure LoweredFunction where
  function : Clight.Function
  stringTable : StringTable
  stringGlobals : List (Clight.Ident × Clight.GlobDef)

/-- Lower a Surface-C function definition starting from `stringTable`: the lowered parameters, body, variables and
temporaries form the Clight function, returned with the final string table and the new string globals. -/
def lowerFunction (context : Context)
    (definition : Surface.FunctionDefinition)
    (stringTable : StringTable := {}) :
    Result LoweredFunction := do
  let computation : LowerM (List (Clight.Ident × Clight.CType) × Clight.Statement) := do
    let parameters ← definition.parameters.mapM (addParameter context)
    let body ← lowerStatements context definition.body
    pure (parameters, Clight.Statement.sourceSeq body)
  let ((parameters, body), state) ←
    computation.run { stringTable := stringTable }
  pure {
    function := {
      returnType := ← ofType context definition.result
      callingConvention := Clight.defaultCallingConvention
      parameters := parameters
      variables := state.variables.reverse
      temporaries := state.temporaries
      body := body
    }
    stringTable := state.stringTable
    stringGlobals :=
      state.newStrings.reverse.map fun (value, identifier) =>
        stringGlobal context identifier value
  }

/--
The calling convention of a declared function: CompCert's default for a prototype and the
unprototyped one for a declaration without a prototype (`Surface.FunctionDeclaration.prototyped`),
as clightgen gives `void lean_initialize();`.
-/
def declarationCallingConvention (declaration : Surface.FunctionDeclaration) :
    Clight.CallingConvention :=
  bif declaration.prototyped then Clight.defaultCallingConvention
  else unprototypedCallingConvention

/-- Lower a Surface-C function declaration to its identifier and an external Clight function with the lowered parameter
and result types and its `declarationCallingConvention`. -/
def lowerFunctionDeclaration (context : Context)
    (declaration : Surface.FunctionDeclaration) :
    Result (Clight.Ident × Clight.GlobDef) := do
  let some identifier := context.identifier declaration.name
    | throw (.missingIdentifier declaration.name)
  let arguments ←
    declaration.parameters.mapM fun parameter =>
      ofType context parameter.type
  let result ← ofType context declaration.result
  let callingConvention := declarationCallingConvention declaration
  let signature :=
    externalSignature arguments result callingConvention
  pure (identifier,
    .function
      (.external
        (externalFunction context declaration.name signature)
        arguments result callingConvention))

/--
Every successful function-declaration lowering produces a Clight function
definition rather than a global variable.
-/
theorem lowerFunctionDeclaration_isFunction
    (context : Context)
    (declaration : Surface.FunctionDeclaration)
    {loweredDefinition : Clight.Ident × Clight.GlobDef}
    (lowering :
      lowerFunctionDeclaration context declaration =
        .ok loweredDefinition) :
    ∃ identifier : Clight.Ident,
      ∃ function : Clight.Fundef,
        loweredDefinition = (identifier, .function function) := by
  unfold lowerFunctionDeclaration at lowering
  cases identifierLookup : context.identifier declaration.name with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      cases argumentLowering :
          declaration.parameters.mapM fun parameter =>
            ofType context parameter.type with
      | error error =>
          simp only [identifierLookup, argumentLowering, Bind.bind,
            Except.bind] at lowering
          cases lowering
      | ok arguments =>
          cases resultLowering : ofType context declaration.result with
          | error error =>
              simp only [identifierLookup, argumentLowering,
                resultLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok result =>
              simp only [identifierLookup, argumentLowering,
                resultLowering, Bind.bind, Except.bind, Pure.pure,
                Except.pure] at lowering
              injection lowering with lowered_eq
              subst loweredDefinition
              exact ⟨identifier, _, rfl⟩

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

/-- Whether a linkage makes its name public: every linkage except `.internal`. -/
def linkageIsPublic : Surface.Linkage → Bool
  | .internal => false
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
The functions that the pinned Lean 4.35.0 `lean.h` defines `static inline`, that EmitC can emit a
prototype of, and that every header build defines as internal functions: `lean_usize_to_nat`
(`lean.h` line 1635), whose prototype `lean_object* lean_usize_to_nat(size_t);` EmitC emits for
`@[extern "lean_usize_to_nat"] USize.toNat`. `Clight1.RuntimeHeader.build`,
`RuntimeHeaderClight.build`, `GeneratedMain.InlineRuntimeHeaderClight.build`,
`GeneratedMain.DataRuntimeHeaderClight.build` and `GeneratedMain.DataSetterRuntimeHeaderClight.build`
define it.

The other `static inline` functions of `lean.h` are not listed. Among them, those of the table
`EmitC.UIntHeaderClight.definitions`, such as `lean_uint8_dec_eq` (`lean.h` line 2178), and the
`dec` wrappers of the `Nat` comparisons, such as `lean_nat_dec_eq` (`lean.h` line 1744), are
defined by the lowered unit that declares them (`headerBodies`, `natCompareBodies`),
`lean_obj_once` (`lean.h` lines 3516-3521) by the lowered unit that defines a once cell, and the
scalar once reads `lean_uint8_once` to `lean_float_once` (lines 3523-3584) by the lowered unit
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

/-- Whether `lowerTranslationUnit` adds `lean_nat_abs` (`lean.h` lines 2115-2122, which `lean.h`
defines `static inline`; the C function of `Int.natAbs`), the `lean_int_to_nat` that it calls
(lines 2106-2113, also `static inline`) and the external `lean_big_int_to_nat` (line 2105) that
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
`lean_usize_of_nat_mk`, `lean.h` lines 2156, 2194, 2231, 2269 and 2315, which `lean.h` defines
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

/-- Whether `lowerTranslationUnit` adds an internal `lean_dec` (`lean.h` line 730, which `lean.h`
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
lines 2154, 2192, 2229, 2267 and 2313, which `lean.h` defines `static inline`)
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
lines 2382, 2523, 2663, 2803 and 2945, which `lean.h` defines `static inline`)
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
Whether `lowerTranslationUnit` adds `lean_nat_to_int` (`lean.h` lines 1879-1889, which `lean.h`
defines `static inline`; the C function of `Int.ofNat`) and the external `lean_big_size_t_to_int`
(`lean.h` line 1844) that its big branch calls to the definitions of `items`: whether `items`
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
lines 2370, 2511, 2651, 2791 and 2933, which `lean.h` defines `static inline`)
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

/-- The definition of `lean_scalar_to_int64` (`lean.h` line 1863, which `lean.h` defines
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
`lean_int_sub` and `lean_int_mul`, `lean.h` lines 1891-1928, and the division functions
`lean_int_div`, `lean_int_ediv`, `lean_int_mod` and `lean_int_emod`, lines 1930-1952, 2011-2043,
1978-2000 and 2045-2075, which `lean.h` defines `static inline`)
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

/-- The conversions of `EmitC.IntArithClight.Signed.all` (`lean_int8_to_int`, `lean_int16_to_int`
and `lean_int32_to_int`, `lean.h` lines 2394, 2535 and 2675, which `lean.h` defines `static
inline`) that `lowerTranslationUnit` adds to the definitions of `items`: those that `items`
declares, does not define, and that `headerFunctionNames` does not list. -/
def toIntBodies (items : List Surface.ExternalItem) : List EmitC.IntArithClight.Signed :=
  Utf8.selectByBytes toIntSymbolBytes EmitC.IntArithClight.Signed.all
    ((functionDeclarationNames items).map Utf8.bytes)
    ((functionDefinitionNames items ++ headerFunctionNames).map Utf8.bytes)

/-- The flag of `signedDefinitions` (`EmitC.IntArithClight.toIntDefinitionsIn`): whether it adds
`lean_int64_to_int`, which the conversions of `toIntBodies items` call, with
`lean_big_int64_to_int`: when `intArithDefinitions` adds no definition (`intArithBodies items` is
empty) and neither the function definitions of `items` nor `headerFunctionNames` name it (the
third flag of `intArithFlags`). -/
def toIntInt64ToInt (items : List Surface.ExternalItem) : Bool :=
  (intArithBodies items).isEmpty && (intArithFlags items).2.2

/-- The kinds of `EmitC.OfNatClight.Kind.all` whose large branch `lean_intN_of_big_int` (`lean.h`
lines 2369, 2510, 2650, 2790 and 2932, which the runtime defines) the bodies of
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
`lean_nat_sub`, `lean_nat_div`, `lean_nat_mod` and `lean_nat_mul`, `lean.h` lines 1658-1676,
1678-1692, 1694-1705 and 1721-1732, `lean_nat_land`, `lean_nat_lor` and `lean_nat_lxor`, lines
1780-1802, and `lean_nat_shiftr`, lines 1813-1822, which `lean.h` defines `static inline`)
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
`lean_int_div_exact`, `lean.h` lines 1707-1719 and 1954-1976, which `lean.h` defines `static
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
symbols of `headerBodies items`, then the symbols that `EmitC.NatCompareClight.definitionsIn`
defines for `natCompareBodies items` (`lean_is_scalar`, `lean_scalar_to_int` when an `Int` order
is selected, and for each comparison its slow path, the comparison and its `dec` wrapper), then
`ofNatIsScalarNames items`, the symbols of `ofNatBodies items`, the signed symbols of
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
    ((headerBodies items).map (·.symbol) ++
    (EmitC.NatCompareClight.symbolsOf (natCompareBodies items) ++
    (ofNatIsScalarNames items ++ ((ofNatBodies items).map (·.symbol) ++
    ((intOfNatBodies items).map (·.intSymbol) ++ ((scalarToInt64Bodies items).map (·.symbol) ++
    ((ofIntBodies items).map (·.ofIntSymbol) ++ (natToIntSymbols items ++
    (ofBitVecSymbols items ++ (intArithSymbols items ++ (signedSymbols items ++
    (natArithSymbols items ++ (natAbsSymbols items ++ divExactSymbols items))))))))))))))

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq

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

/-- The definition of the scalar once read `kind` (`lean.h` lines 3523-3584): the Clight1 function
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
of `items`: `lean_obj_once` (`lean.h` lines 3516-3521) when `items` defines a once cell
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
`EmitC.UIntHeaderClight.headerDefinition`), then that of each kind of `intOfNatBodies items`
(`EmitC.OfNatClight.intDefinition`), then the table body of `lean_scalar_to_int64` of
`scalarToInt64Bodies items`, then that of each kind of `ofIntBodies items`
(`EmitC.OfNatClight.ofIntDefinition`), then `natToIntDefinitions context items`. The large
branches of the conversions call `lean_uintN_of_big_nat`, which the lowered unit does not
declare, as the large branch of `lean_uint64_to_nat` calls `lean_big_uint64_to_nat`, and
`lean_intN_of_big_int`, which `signedDefinitions` declares (`intBigKinds`). -/
def ofNatDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let isScalar ← (ofNatIsScalarNames items).mapM fun name => do
    let identifier ← EmitC.UIntHeaderClight.identifierIn context name
    pure (identifier,
      Clight.GlobDef.function
        (AdaptedHeader.isScalarFundef (pointerType context.leanObjectType)))
  let bodies ← (ofNatBodies items).mapM fun kind =>
    EmitC.UIntHeaderClight.headerDefinition context (EmitC.OfNatClight.definition kind)
  let intBodies ← (intOfNatBodies items).mapM fun kind =>
    EmitC.UIntHeaderClight.headerDefinition context (EmitC.OfNatClight.intDefinition kind)
  let scalarToInt64 ← (scalarToInt64Bodies items).mapM
    (EmitC.UIntHeaderClight.headerDefinition context)
  let ofIntBodies ← (ofIntBodies items).mapM fun kind =>
    EmitC.UIntHeaderClight.headerDefinition context (EmitC.OfNatClight.ofIntDefinition kind)
  let natToInt ← natToIntDefinitions context items
  pure (isScalar ++ bodies ++ intBodies ++ scalarToInt64 ++ ofIntBodies ++ natToInt)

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
the table bodies of `headerBodies items` (`EmitC.UIntHeaderClight.headerDefinition`), then the
comparison definitions of `natCompareBodies items` (`EmitC.NatCompareClight.definitionsIn`), then
the `ofNat` definitions of `ofNatDefinitions`, then the definitions of the once reads
of `onceDefinitions`, then the `ofBitVec` definitions of `ofBitVecUnitDefinitions`, then the `Int`
definitions of `intArithDefinitions`, then the conversions and declarations of
`signedDefinitions`, then the `Nat` definitions of `natArithDefinitions`, then the definitions of
`lean_nat_abs` of `natAbsDefinitions`, then the exact quotients of `divExactDefinitions`.
-/
def headerDefinitions (context : Context) (items : List Surface.ExternalItem) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  let bodies ← (headerBodies items).mapM (EmitC.UIntHeaderClight.headerDefinition context)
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
      ∀ value ∈ values, property value
  | [], _, built, _, member => by
      cases built
      cases member
  | _ :: _, _, built, _, member => by
      lowering_cases built with headValue tailValues
      subst built
      rcases List.mem_cons.mp member with rfl | tailMember
      · exact each hheadValue
      · exact forall_mem_of_mapM_eq_ok each htailValues _ tailMember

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
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨_, _, rfl⟩
      rcases List.mem_append.mp member with scalarToIntMember | listMember
      · unfold EmitC.NatCompareClight.scalarToIntDefinitions at scalarToIntBuilt
        split at scalarToIntBuilt
        · obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp scalarToIntBuilt
          obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
          obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
          obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
          cases built
          rcases List.mem_singleton.mp scalarToIntMember with rfl
          exact ⟨_, _, rfl⟩
        · cases scalarToIntBuilt
          cases scalarToIntMember
      · obtain ⟨list, listMember, entryMember⟩ := List.mem_flatten.mp listMember
        refine forall_mem_of_mapM_eq_ok
          (property := fun list => ∀ entry ∈ list, ∃ name function,
            entry = (name, .function function))
          (fun {comparison list} built => ?_) listsBuilt list listMember entry entryMember
        unfold EmitC.NatCompareClight.comparisonDefinitions at built
        obtain ⟨ids, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
        obtain ⟨dec, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
        cases built
        intro entry member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- Every definition of a successful `ofNatDefinitions context items` is a function. -/
theorem exists_of_mem_ofNatDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : ofNatDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold ofNatDefinitions at built
  lowering_cases built with isScalar bodies intBodies scalarToInt64 ofIntBodies natToInt
  subst built
  have header : ∀ {definition : EmitC.UIntHeaderClight.Definition}
      {entry : Clight.Ident × Clight.GlobDef},
      EmitC.UIntHeaderClight.headerDefinition context definition = .ok entry →
        ∃ name function, entry = (name, .function function) := by
    intro definition entry built
    unfold EmitC.UIntHeaderClight.headerDefinition at built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨_, _, rfl⟩
  rcases List.mem_append.mp member with member | natToIntMember
  rotate_left
  · unfold natToIntDefinitions at hnatToInt
    split at hnatToInt
    · lowering_cases hnatToInt with ids symbol
      cases hnatToInt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at natToIntMember
      rcases natToIntMember with rfl | rfl <;> exact ⟨_, _, rfl⟩
    · cases hnatToInt
      cases natToIntMember
  rcases List.mem_append.mp member with member | ofIntMember
  · rcases List.mem_append.mp member with member | scalarToInt64Member
    · rcases List.mem_append.mp member with member | intMember
      · rcases List.mem_append.mp member with isScalarMember | bodyMember
        · refine forall_mem_of_mapM_eq_ok
            (property := fun entry => ∃ name function, entry = (name, .function function))
            (fun {name entry} built => ?_) hisScalar entry isScalarMember
          obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
          cases built
          exact ⟨_, _, rfl⟩
        · exact forall_mem_of_mapM_eq_ok
            (property := fun entry => ∃ name function, entry = (name, .function function))
            (fun {_ _} built => header built) hbodies entry bodyMember
      · exact forall_mem_of_mapM_eq_ok
          (property := fun entry => ∃ name function, entry = (name, .function function))
          (fun {_ _} built => header built) hintBodies entry intMember
    · exact forall_mem_of_mapM_eq_ok
        (property := fun entry => ∃ name function, entry = (name, .function function))
        (fun {_ _} built => header built) hscalarToInt64 entry scalarToInt64Member
  · exact forall_mem_of_mapM_eq_ok
      (property := fun entry => ∃ name function, entry = (name, .function function))
      (fun {_ _} built => header built) hofIntBodies entry ofIntMember

/-- Every definition of a successful `ofBitVecUnitDefinitions context items` is a function. -/
theorem exists_of_mem_ofBitVecUnitDefinitions {context : Context}
    {items : List Surface.ExternalItem} {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : ofBitVecUnitDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold ofBitVecUnitDefinitions at built
  obtain ⟨bodies, bodiesBuilt, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
  have header : ∀ {definition : EmitC.UIntHeaderClight.Definition}
      {entry : Clight.Ident × Clight.GlobDef},
      EmitC.UIntHeaderClight.headerDefinition context definition = .ok entry →
        ∃ name function, entry = (name, .function function) := by
    intro definition entry built
    unfold EmitC.UIntHeaderClight.headerDefinition at built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨_, _, rfl⟩
  have body : ∀ entry ∈ bodies, ∃ name function, entry = (name, .function function) :=
    forall_mem_of_mapM_eq_ok
      (property := fun entry => ∃ name function, entry = (name, .function function))
      (fun {_ _} built => header built) bodiesBuilt
  split at built
  · obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    rcases List.mem_append.mp member with bodyMember | decMember
    · exact body entry bodyMember
    · rcases List.mem_singleton.mp decMember with rfl
      exact ⟨_, _, rfl⟩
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
  have kinds : ∀ entry ∈ bodies.flatten, ∃ name function, entry = (name, .function function) := by
    intro entry member
    obtain ⟨list, listMember, entryMember⟩ := List.mem_flatten.mp member
    refine forall_mem_of_mapM_eq_ok
      (property := fun list => ∀ entry ∈ list, ∃ name function, entry = (name, .function function))
      (fun {kind list} built => ?_) hbodies list listMember entry entryMember
    unfold EmitC.IntArithClight.kindDefinitions at built
    lowering_cases built with symbol big
    cases built
    intro entry member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨_, _, rfl⟩
  have scalarToInt64Function : ∀ entry ∈ scalarToInt64Body,
      ∃ name function, entry = (name, .function function) := by
    unfold EmitC.IntArithClight.scalarToInt64Definitions at hscalarToInt64Body
    split at hscalarToInt64Body
    · obtain ⟨header, headerBuilt, rfl⟩ :=
        CertiLean.Tactic.LoweringCases.map_ok.mp hscalarToInt64Body
      intro entry member
      rcases List.mem_singleton.mp member with rfl
      unfold EmitC.UIntHeaderClight.headerDefinition at headerBuilt
      obtain ⟨_, -, headerBuilt⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp headerBuilt
      obtain ⟨_, -, headerBuilt⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp headerBuilt
      cases headerBuilt
      exact ⟨_, _, rfl⟩
    · cases hscalarToInt64Body
      intro entry member
      cases member
  simp only [List.mem_append] at member
  rcases member with (((isScalarMember | scalarMember) | int64Member) | scalarToIntMember) |
    kindMember
  · split at isScalarMember
    · rcases List.mem_singleton.mp isScalarMember with rfl
      exact ⟨_, _, rfl⟩
    · cases isScalarMember
  · exact scalarToInt64Function entry scalarMember
  · split at int64Member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at int64Member
      rcases int64Member with rfl | rfl <;> exact ⟨_, _, rfl⟩
    · cases int64Member
  · split at scalarToIntMember
    · rcases List.mem_singleton.mp scalarToIntMember with rfl
      exact ⟨_, _, rfl⟩
    · cases scalarToIntMember
  · exact kinds entry kindMember

/-- Every definition of a successful `signedDefinitions context items` is a function. -/
theorem exists_of_mem_signedDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : signedDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold signedDefinitions at built
  lowering_cases built with toInt intBig
  subst built
  rcases List.mem_append.mp member with toIntMember | intBigMember
  · generalize toIntBodies items = selected at htoInt
    generalize toIntInt64ToInt items = int64ToInt at htoInt
    cases selected with
    | nil =>
      cases htoInt
      cases toIntMember
    | cons signed rest =>
    unfold EmitC.IntArithClight.toIntDefinitionsIn at htoInt
    obtain ⟨ids, -, htoInt⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp htoInt
    obtain ⟨bodies, hbodies, htoInt⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp htoInt
    cases htoInt
    rcases List.mem_append.mp toIntMember with int64Member | bodyMember
    · split at int64Member
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at int64Member
        rcases int64Member with rfl | rfl <;> exact ⟨_, _, rfl⟩
      · cases int64Member
    · exact forall_mem_of_mapM_eq_ok
        (property := fun entry => ∃ name function, entry = (name, .function function))
        (fun {signed entry} built => by
          unfold EmitC.IntArithClight.toIntDefinition at built
          lowering_cases built with symbol arg
          cases built
          exact ⟨_, _, rfl⟩) hbodies entry bodyMember
  · unfold intBigDefinitions at hintBig
    exact forall_mem_of_mapM_eq_ok
      (property := fun entry => ∃ name function, entry = (name, .function function))
      (fun {kind entry} built => by
        obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
        cases built
        exact ⟨_, _, rfl⟩) hintBig entry intBigMember

/-- Every definition of a successful `natArithDefinitions context items` is a function. -/
theorem exists_of_mem_natArithDefinitions {context : Context} {items : List Surface.ExternalItem}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (built : natArithDefinitions context items = .ok definitions)
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ definitions) :
    ∃ name function, entry = (name, .function function) := by
  unfold natArithDefinitions at built
  lowering_cases built with isScalar bodies
  subst built
  rcases List.mem_append.mp member with isScalarMember | bodyMember
  · refine forall_mem_of_mapM_eq_ok
      (property := fun entry => ∃ name function, entry = (name, .function function))
      (fun {name entry} built => ?_) hisScalar entry isScalarMember
    obtain ⟨_, -, built⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp built
    cases built
    exact ⟨_, _, rfl⟩
  · unfold EmitC.NatArithClight.definitionsIn at hbodies
    obtain ⟨lists, hlists, hbodies⟩ := CertiLean.Tactic.LoweringCases.bind_ok.mp hbodies
    cases hbodies
    obtain ⟨list, listMember, entryMember⟩ := List.mem_flatten.mp bodyMember
    refine forall_mem_of_mapM_eq_ok
      (property := fun list => ∀ entry ∈ list, ∃ name function, entry = (name, .function function))
      (fun {kind list} built => ?_) hlists list listMember entry entryMember
    unfold EmitC.NatArithClight.kindDefinitions at built
    lowering_cases built with symbol big function overflow
    cases built
    intro entry member
    rcases List.mem_append.mp member with front | last
    · rcases List.mem_cons.mp front with rfl | overflowMember
      · exact ⟨_, _, rfl⟩
      clear member front
      cases kind
      case mul =>
        unfold EmitC.NatArithClight.Kind.overflowDefinitions at hoverflow
        lowering_cases hoverflow with overflowIdentifier
        subst hoverflow
        rcases List.mem_singleton.mp overflowMember with rfl
        exact ⟨_, _, rfl⟩
      all_goals
        cases hoverflow
        exact absurd overflowMember List.not_mem_nil
    · rcases List.mem_singleton.mp last with rfl
      exact ⟨_, _, rfl⟩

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
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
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
  have kinds : ∀ entry ∈ bodies.flatten, ∃ name function, entry = (name, .function function) := by
    intro entry member
    obtain ⟨list, listMember, entryMember⟩ := List.mem_flatten.mp member
    refine forall_mem_of_mapM_eq_ok
      (property := fun list => ∀ entry ∈ list, ∃ name function, entry = (name, .function function))
      (fun {kind list} built => ?_) hbodies list listMember entry entryMember
    unfold EmitC.DivExactClight.kindDefinitions at built
    lowering_cases built with symbol big function
    cases built
    intro entry member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨_, _, rfl⟩
  simp only [List.mem_append] at member
  rcases member with ((isScalarMember | int64Member) | scalarToIntMember) | kindMember
  · split at isScalarMember
    · rcases List.mem_singleton.mp isScalarMember with rfl
      exact ⟨_, _, rfl⟩
    · cases isScalarMember
  · split at int64Member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at int64Member
      rcases int64Member with rfl | rfl <;> exact ⟨_, _, rfl⟩
    · cases int64Member
  · split at scalarToIntMember
    · rcases List.mem_singleton.mp scalarToIntMember with rfl
      exact ⟨_, _, rfl⟩
    · cases scalarToIntMember
  · exact kinds entry kindMember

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
  rcases List.mem_append.mp member with member | divExactMember
  rotate_left
  · exact exists_of_mem_divExactDefinitions hdivExactBodies divExactMember
  rcases List.mem_append.mp member with member | natAbsMember
  rotate_left
  · exact exists_of_mem_natAbsDefinitions hnatAbsBodies natAbsMember
  rcases List.mem_append.mp member with member | natArithMember
  rotate_left
  · exact exists_of_mem_natArithDefinitions hnatArithBodies natArithMember
  rcases List.mem_append.mp member with member | signedMember
  rotate_left
  · exact exists_of_mem_signedDefinitions hsignedBodies signedMember
  rcases List.mem_append.mp member with member | intArithMember
  rotate_left
  · exact exists_of_mem_intArithDefinitions hintArithBodies intArithMember
  rcases List.mem_append.mp member with member | ofBitVecMember
  rotate_left
  · exact exists_of_mem_ofBitVecUnitDefinitions hofBitVecBodies ofBitVecMember
  rcases List.mem_append.mp member with member | onceMember
  · rcases List.mem_append.mp member with member | ofNatMember
    · rcases List.mem_append.mp member with bodyMember | natMember
      · obtain ⟨_, _, _, _, rfl⟩ :=
          EmitC.UIntHeaderClight.exists_of_mem_mapM_headerDefinition hbodies bodyMember
        exact ⟨_, _, rfl⟩
      · exact exists_of_mem_natCompareDefinitions hnatBodies natMember
    · exact exists_of_mem_ofNatDefinitions hofNatBodies ofNatMember
  · rcases exists_of_mem_onceDefinitions honceBodies onceMember with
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

/--
Evidence that one unshadowed Surface-C function declaration was lowered to
its exact external-function definition and occurs in a Clight definition
list.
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

/- `redeclares` and `lowerItems` compare strings by their UTF-8 bytes (`Utf8.decEq`, which is
`instDecidableEqString` by `Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide
`String.decEq`. -/

/--
Whether `items` declares the function of `declaration` again with the same declaration. Lean
4.35's EmitC prints one declaration for each Lean declaration that the module uses, and two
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
  induction items generalizing stringTable lowered with
  | nil =>
      simp at itemMember
  | cons head tail inductionHypothesis =>
      cases head with
      | «include» header =>
          unfold lowerItems at lowering
          cases lowering
      | conditional condition thenItems elseItems =>
          unfold lowerItems at lowering
          cases lowering
      | pragma body =>
          unfold lowerItems at lowering
          cases lowering
      | functionDeclaration declaration =>
          simp only [List.mem_cons] at itemMember
          rcases itemMember with impossible | tailMember
          · cases impossible
          · unfold lowerItems at lowering
            cases tailLowering :
                lowerItems context definedFunctions tail stringTable with
            | error error =>
                simp only [tailLowering, Bind.bind, Except.bind] at lowering
                cases lowering
            | ok loweredTail =>
                simp only [tailLowering, Bind.bind, Except.bind] at lowering
                split at lowering
                · injection lowering with lowered_eq
                  subst lowered
                  exact inductionHypothesis tailMember tailLowering
                · cases declarationLowering :
                      lowerFunctionDeclaration context declaration with
                  | error error =>
                      simp only [declarationLowering] at lowering
                      cases lowering
                  | ok loweredDeclaration =>
                      simp only [declarationLowering,
                        Pure.pure, Except.pure] at lowering
                      injection lowering with lowered_eq
                      subst lowered
                      obtain ⟨identifier, occurrenceStringTable,
                          loweredFunction, identifier_eq, functionLowering,
                          member, final⟩ :=
                        inductionHypothesis tailMember tailLowering
                      exact
                        ⟨identifier, occurrenceStringTable, loweredFunction,
                          identifier_eq, functionLowering,
                          List.mem_cons_of_mem _ member, final⟩
      | functionDefinition headDefinition =>
          simp only [List.mem_cons] at itemMember
          unfold lowerItems at lowering
          cases functionLowering :
              lowerFunction context headDefinition stringTable with
          | error error =>
              simp only [functionLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok loweredHead =>
              cases tailLowering :
                  lowerItems context definedFunctions tail
                    loweredHead.stringTable with
              | error error =>
                  simp only [functionLowering, tailLowering, Bind.bind,
                    Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  cases identifierLookup :
                      context.identifier headDefinition.name with
                  | none =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind] at lowering
                      cases lowering
                  | some headIdentifier =>
                      simp only [functionLowering, tailLowering,
                        identifierLookup, Bind.bind, Except.bind,
                        Pure.pure, Except.pure] at lowering
                      injection lowering with lowered_eq
                      subst lowered
                      rcases itemMember with head_eq | tailMember
                      · injection head_eq with definition_eq
                        subst headDefinition
                        exact
                          ⟨headIdentifier, stringTable, loweredHead,
                            identifierLookup, functionLowering,
                            List.mem_cons_self, tailFinal (lowered := loweredTail) tailLowering⟩
                      · obtain ⟨identifier, occurrenceStringTable,
                            loweredFunction, identifier_eq, targetLowering,
                            member, final⟩ :=
                          inductionHypothesis tailMember tailLowering
                        exact
                          ⟨identifier, occurrenceStringTable,
                            loweredFunction, identifier_eq, targetLowering,
                            List.mem_cons_of_mem _ member, final⟩
      | globalDefinition global =>
          simp only [List.mem_cons] at itemMember
          rcases itemMember with impossible | tailMember
          · cases impossible
          · unfold lowerItems at lowering
            cases globalLowering :
                lowerGlobalDefinition context global with
            | error error =>
                simp only [globalLowering, Bind.bind, Except.bind] at lowering
                cases lowering
            | ok loweredGlobal =>
                cases tailLowering :
                    lowerItems context definedFunctions tail stringTable with
                | error error =>
                    simp only [globalLowering, tailLowering, Bind.bind,
                      Except.bind] at lowering
                    cases lowering
                | ok loweredTail =>
                    simp only [globalLowering, tailLowering, Bind.bind,
                      Except.bind, Pure.pure, Except.pure] at lowering
                    injection lowering with lowered_eq
                    subst lowered
                    obtain ⟨identifier, occurrenceStringTable,
                        loweredFunction, identifier_eq, functionLowering,
                        member, final⟩ :=
                      inductionHypothesis tailMember tailLowering
                    exact
                      ⟨identifier, occurrenceStringTable, loweredFunction,
                        identifier_eq, functionLowering,
                        List.mem_cons_of_mem _ member, final⟩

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
  induction items generalizing stringTable lowered with
  | nil =>
      simp at itemMember
  | cons head tail inductionHypothesis =>
      cases head with
      | «include» header =>
          unfold lowerItems at lowering
          cases lowering
      | conditional condition thenItems elseItems =>
          unfold lowerItems at lowering
          cases lowering
      | pragma body =>
          unfold lowerItems at lowering
          cases lowering
      | functionDeclaration headDeclaration =>
          simp only [List.mem_cons] at itemMember
          unfold lowerItems at lowering
          cases tailLowering :
              lowerItems context definedFunctions tail stringTable with
          | error error =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok loweredTail =>
              simp only [tailLowering, Bind.bind, Except.bind] at lowering
              split at lowering
              · next skipped =>
                injection lowering with lowered_eq
                subst lowered
                rcases itemMember with head_eq | tailMember
                · injection head_eq with declaration_eq
                  subst headDeclaration
                  rw [CertiLean.EmitC.Utf8.beq_eq, notDefined, Bool.false_or] at skipped
                  exact inductionHypothesis (mem_of_redeclares skipped) tailLowering
                · exact
                    inductionHypothesis tailMember tailLowering
              · cases declarationLowering :
                    lowerFunctionDeclaration context headDeclaration with
                | error error =>
                    simp only [declarationLowering] at lowering
                    cases lowering
                | ok loweredDeclaration =>
                    simp only [declarationLowering,
                      Pure.pure, Except.pure] at lowering
                    injection lowering with lowered_eq
                    subst lowered
                    rcases itemMember with head_eq | tailMember
                    · injection head_eq with declaration_eq
                      subst headDeclaration
                      exact
                        ⟨loweredDeclaration, declarationLowering,
                          List.mem_cons_self⟩
                    · obtain ⟨targetDefinition, targetLowering, member⟩ :=
                        inductionHypothesis tailMember tailLowering
                      exact
                        ⟨targetDefinition, targetLowering,
                          List.mem_cons_of_mem _ member⟩
      | functionDefinition headDefinition =>
          simp only [List.mem_cons] at itemMember
          rcases itemMember with impossible | tailMember
          · cases impossible
          · unfold lowerItems at lowering
            cases functionLowering :
                lowerFunction context headDefinition stringTable with
            | error error =>
                simp only [functionLowering, Bind.bind, Except.bind]
                  at lowering
                cases lowering
            | ok loweredHead =>
                cases tailLowering :
                    lowerItems context definedFunctions tail
                      loweredHead.stringTable with
                | error error =>
                    simp only [functionLowering, tailLowering, Bind.bind,
                      Except.bind] at lowering
                    cases lowering
                | ok loweredTail =>
                    cases identifierLookup :
                        context.identifier headDefinition.name with
                    | none =>
                        simp only [functionLowering, tailLowering,
                          identifierLookup, Bind.bind, Except.bind]
                          at lowering
                        cases lowering
                    | some headIdentifier =>
                        simp only [functionLowering, tailLowering,
                          identifierLookup, Bind.bind, Except.bind,
                          Pure.pure, Except.pure] at lowering
                        injection lowering with lowered_eq
                        subst lowered
                        obtain ⟨targetDefinition, targetLowering, member⟩ :=
                          inductionHypothesis tailMember tailLowering
                        exact
                          ⟨targetDefinition, targetLowering,
                            List.mem_cons_of_mem _ member⟩
      | globalDefinition global =>
          simp only [List.mem_cons] at itemMember
          rcases itemMember with impossible | tailMember
          · cases impossible
          · unfold lowerItems at lowering
            cases globalLowering :
                lowerGlobalDefinition context global with
            | error error =>
                simp only [globalLowering, Bind.bind, Except.bind]
                  at lowering
                cases lowering
            | ok loweredGlobal =>
                cases tailLowering :
                    lowerItems context definedFunctions tail stringTable with
                | error error =>
                    simp only [globalLowering, tailLowering, Bind.bind,
                      Except.bind] at lowering
                    cases lowering
                | ok loweredTail =>
                    simp only [globalLowering, tailLowering, Bind.bind,
                      Except.bind, Pure.pure, Except.pure] at lowering
                    injection lowering with lowered_eq
                    subst lowered
                    obtain ⟨targetDefinition, targetLowering, member⟩ :=
                      inductionHypothesis tailMember tailLowering
                    exact
                      ⟨targetDefinition, targetLowering,
                        List.mem_cons_of_mem _ member⟩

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
  induction items generalizing stringTable lowered with
  | nil =>
      simp at itemMember
  | cons head tail inductionHypothesis =>
      cases head with
      | «include» header =>
          unfold lowerItems at lowering
          cases lowering
      | conditional condition thenItems elseItems =>
          unfold lowerItems at lowering
          cases lowering
      | pragma body =>
          unfold lowerItems at lowering
          cases lowering
      | functionDeclaration declaration =>
          simp only [List.mem_cons] at itemMember
          rcases itemMember with impossible | tailMember
          · cases impossible
          · unfold lowerItems at lowering
            cases tailLowering :
                lowerItems context definedFunctions tail stringTable with
            | error error =>
                simp only [tailLowering, Bind.bind, Except.bind] at lowering
                cases lowering
            | ok loweredTail =>
                simp only [tailLowering, Bind.bind, Except.bind] at lowering
                split at lowering
                · injection lowering with lowered_eq
                  subst lowered
                  exact inductionHypothesis tailMember tailLowering
                · cases declarationLowering :
                      lowerFunctionDeclaration context declaration with
                  | error error =>
                      simp only [declarationLowering] at lowering
                      cases lowering
                  | ok loweredDeclaration =>
                      simp only [declarationLowering,
                        Pure.pure, Except.pure] at lowering
                      injection lowering with lowered_eq
                      subst lowered
                      obtain ⟨targetDefinition, targetLowering, member⟩ :=
                        inductionHypothesis tailMember tailLowering
                      exact
                        ⟨targetDefinition, targetLowering,
                          List.mem_cons_of_mem _ member⟩
      | functionDefinition function =>
          simp only [List.mem_cons] at itemMember
          rcases itemMember with impossible | tailMember
          · cases impossible
          · unfold lowerItems at lowering
            cases functionLowering :
                lowerFunction context function stringTable with
            | error error =>
                simp only [functionLowering,
                  Bind.bind, Except.bind] at lowering
                cases lowering
            | ok loweredFunction =>
                cases tailLowering :
                    lowerItems context definedFunctions tail
                      loweredFunction.stringTable with
                | error error =>
                    simp only [functionLowering, tailLowering,
                      Bind.bind, Except.bind] at lowering
                    cases lowering
                | ok loweredTail =>
                    cases identifierLookup :
                        context.identifier function.name with
                    | none =>
                        simp only [functionLowering, tailLowering,
                          identifierLookup, Bind.bind, Except.bind]
                          at lowering
                        cases lowering
                    | some identifier =>
                        simp only [functionLowering, tailLowering,
                          identifierLookup, Bind.bind, Except.bind,
                          Pure.pure, Except.pure] at lowering
                        injection lowering with lowered_eq
                        subst lowered
                        obtain ⟨targetDefinition, targetLowering, member⟩ :=
                          inductionHypothesis tailMember tailLowering
                        exact
                          ⟨targetDefinition, targetLowering,
                            List.mem_cons_of_mem _ member⟩
      | globalDefinition headDefinition =>
          simp only [List.mem_cons] at itemMember
          unfold lowerItems at lowering
          cases globalLowering :
              lowerGlobalDefinition context headDefinition with
          | error error =>
              simp only [globalLowering, Bind.bind, Except.bind] at lowering
              cases lowering
          | ok loweredGlobal =>
              cases tailLowering :
                  lowerItems context definedFunctions tail stringTable with
              | error error =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind] at lowering
                  cases lowering
              | ok loweredTail =>
                  simp only [globalLowering, tailLowering,
                    Bind.bind, Except.bind, Pure.pure, Except.pure]
                    at lowering
                  injection lowering with lowered_eq
                  subst lowered
                  rcases itemMember with head_eq | tailMember
                  · injection head_eq with definition_eq
                    subst headDefinition
                    exact
                      ⟨loweredGlobal, globalLowering,
                        List.mem_cons_self⟩
                  · obtain ⟨targetDefinition, targetLowering, member⟩ :=
                      inductionHypothesis tailMember tailLowering
                    exact
                      ⟨targetDefinition, targetLowering,
                        List.mem_cons_of_mem _ member⟩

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
Identifiers are compared by their numbers `Clight.Positive.toNat` with `Nat.beq`, which the
kernel decides in one step once both numbers are literals, and the kernel computes the number of
each identifier once. The decidable equality of `Clight.Positive` walks the bits of both
identifiers on every comparison, and an address of a static is compared with every definition
before it. The compiled code runs `unresolvedAddressesByBits` in place of it.
-/
def unresolvedAddresses (definitions : List (Clight.Ident × Clight.GlobDef)) :
    List Clight.Ident :=
  (initializerAddresses definitions).filter fun identifier =>
    !((definitions.map Prod.fst).map Clight.Positive.toNat).any (Nat.beq identifier.toNat)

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
      refine List.mem_filter.mpr ⟨inAddresses, ?_⟩
      rw [Bool.not_eq_true', List.any_eq_false]
      intro number numberMember same
      obtain ⟨other, otherMember, rfl⟩ := List.mem_map.mp numberMember
      rw [Clight.Positive.toNat_injective (Nat.eq_of_beq_eq_true same)] at defined
      exact defined otherMember
    rw [resolved] at unresolved
    exact absurd unresolved List.not_mem_nil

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

/-- `unresolvedAddresses` is `unresolvedAddressesByBits`: `Clight.Positive.toNat` is injective
(`Clight.Positive.toNat_injective`). -/
@[csimp] theorem unresolvedAddresses_eq_unresolvedAddressesByBits :
    @unresolvedAddresses = @unresolvedAddressesByBits := by
  funext definitions
  have same : ∀ identifier : Clight.Ident,
      ((definitions.map Prod.fst).map Clight.Positive.toNat).any (Nat.beq identifier.toNat) =
        (definitions.map Prod.fst).contains identifier := by
    intro identifier
    rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
    constructor
    · rintro ⟨number, numberMember, equal⟩
      obtain ⟨other, otherMember, rfl⟩ := List.mem_map.mp numberMember
      rw [Clight.Positive.toNat_injective (Nat.eq_of_beq_eq_true equal)]
      exact otherMember
    · intro member
      exact ⟨identifier.toNat, List.mem_map_of_mem member, Nat.beq_refl _⟩
  simp only [unresolvedAddresses, unresolvedAddressesByBits, same]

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
  unfold lowerTranslationUnit at lowering
  cases itemsLowering :
      lowerItems context (definedFunctionNames unit.items) unit.items {} with
  | error error =>
      simp only [itemsLowering, Bind.bind, Except.bind] at lowering
      cases lowering
  | ok items =>
      simp only [itemsLowering, Bind.bind, Except.bind] at lowering
      cases bodiesLowering : headerDefinitions context unit.items with
      | error error =>
          simp only [bodiesLowering] at lowering
          cases lowering
      | ok bodies =>
          simp only [bodiesLowering] at lowering
          cases addresses : unresolvedAddresses items.definitions with
          | nil =>
              simp only [addresses, Pure.pure, Except.pure] at lowering
              injection lowering with lowered_eq
              exact ⟨items, bodies, rfl, rfl, addresses, lowered_eq.symm⟩
          | cons identifier identifiers =>
              simp only [addresses] at lowering
              cases lowering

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
as an exact external Clight function.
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
