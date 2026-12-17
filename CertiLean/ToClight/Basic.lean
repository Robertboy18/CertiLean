/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Clight
import CertiLean.EmitC.Surface

/-!
# Core of the Surface-C to Clight lowering

The definitions every later lowering lemma works with. `Context` supplies the target
model, the source and fresh identifier tables, named types, the Lean object type, sizes
and global initializers; `Error` and `Result` describe failures. The module translates
signedness, types (`ofType`, `ofTypes`), operators and external signatures, builds
string globals, and defines the lowering `State` with its `StringTable` and the monad
`LowerM`.

Local management follows: `resolveIdentifier`, `findLocal?`, `addLocal` and
`addDeclaredLocal` with their success and preservation lemmas (a declared automatic variable
enters the variable list through `addVariable`, which adds no second entry of the same
identifier and type, compared by `Source.Claim.typeBeq`, `Source.Claim.eq_of_typeBeq`), `freshTemporary` with
`FreshTemporaryCertificate`, and `registerString`. The expression lowerers `lowerExpr`,
`lowerExprList` and `lowerLValue` place calls in fresh temporaries behind setup
statements. Finally, `FreshIdentifierSupply` certifies a resolved, injective temporary
identifier at every allocator index, and `certificate` specializes it to the next
temporary of one lowering state, so clients need neither classical choice nor an
unrelated temporary name.
-/

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318

mutual
/-- Boolean equality of Clight types. -/
def typeBeq : Clight.CType → Clight.CType → Bool
  | .void, .void => true
  | .int size signedness attr, .int size' signedness' attr' =>
    decide (size = size') && decide (signedness = signedness') && decide (attr = attr')
  | .long signedness attr, .long signedness' attr' =>
    decide (signedness = signedness') && decide (attr = attr')
  | .float size attr, .float size' attr' => decide (size = size') && decide (attr = attr')
  | .pointer element attr, .pointer element' attr' =>
    typeBeq element element' && decide (attr = attr')
  | .array element length attr, .array element' length' attr' =>
    typeBeq element element' && decide (length = length') && decide (attr = attr')
  | .function arguments result convention, .function arguments' result' convention' =>
    typesBeq arguments arguments' && typeBeq result result' && decide (convention = convention')
  | .struct name attr, .struct name' attr' => decide (name = name') && decide (attr = attr')
  | .union name attr, .union name' attr' => decide (name = name') && decide (attr = attr')
  | _, _ => false
/-- Boolean equality of lists of Clight types. -/
def typesBeq : List Clight.CType → List Clight.CType → Bool
  | [], [] => true
  | type :: types, type' :: types' => typeBeq type type' && typesBeq types types'
  | _, _ => false
end

/-- `typeBeq` decides equality. -/
theorem eq_of_typeBeq :
    ∀ {type type' : Clight.CType}, typeBeq type type' = true → type = type' := by
  intro type
  induction type using Clight.CType.rec
    (motive_2 := fun types => ∀ {types'}, typesBeq types types' = true → types = types') with
  | void => intro type' h; cases type' <;> simp_all [typeBeq]
  | int => intro type' h; cases type' <;> simp_all [typeBeq]
  | long => intro type' h; cases type' <;> simp_all [typeBeq]
  | float => intro type' h; cases type' <;> simp_all [typeBeq]
  | pointer _ _ ih =>
    intro type' h; cases type' <;> simp [typeBeq] at h; rw [ih h.1, h.2]
  | array _ _ _ ih =>
    intro type' h; cases type' <;> simp [typeBeq] at h; rw [ih h.1.1, h.1.2, h.2]
  | function _ _ _ ih ih' =>
    intro type' h; cases type' <;> simp [typeBeq] at h; rw [ih h.1.1, ih' h.1.2, h.2]
  | struct => intro type' h; cases type' <;> simp_all [typeBeq]
  | union => intro type' h; cases type' <;> simp_all [typeBeq]
  | nil => rename_i types' h; cases types' <;> simp_all [typesBeq]
  | cons _ _ ih ih' =>
    rename_i types' h; cases types' <;> simp [typesBeq] at h; rw [ih h.1, ih' h.2]

end CertiLean.Source.Claim

namespace CertiLean.EmitC.ToClight

open CertiLean.EmitC

open CertiLean.CompCert.V318

/-- Whether a lowered local is a Clight stack variable (`variable`) or a Clight temporary (`temporary`). -/
inductive LocalKind where
  | variable
  | temporary
  deriving Repr, DecidableEq

/-- A local binding of the lowerer: the Surface-C source name, its Clight identifier and type, and its `LocalKind`. -/
structure LocalBinding where
  sourceName : String
  identifier : Clight.Ident
  type : Clight.CType
  kind : LocalKind

/-- The fixed inputs of the Surface-C to Clight lowering: the valid target model, the source and fresh identifier
tables, named types, the Lean object type, the builtin-function test, object sizes, and global initializers. -/
structure Context where
  target : Surface.TargetModel
  targetValid : target.Valid
  identifier : String → Option Clight.Ident
  freshIdentifier : Nat → Option Clight.Ident
  namedType : String → Option Clight.CType
  leanObjectType : Clight.CType
  isBuiltinFunction : String → Bool := fun _ => false
  sizeOf : Clight.CType → Option Int := fun _ => none
  globalInitializer :
    Surface.GlobalDefinition → Option (List Clight.InitData) :=
      fun _ => none

/--
Successful source-name allocations do not identify two different C names.
Agreement with CompCert's positive-atom table is discharged at the
translation-unit boundary.
-/
def Context.SourceIdentifiersInjective
    (context : Context) : Prop :=
  ∀ {left right : String} {identifier : Clight.Ident},
    context.identifier left = some identifier →
    context.identifier right = some identifier →
    left = right

/-- If `context.SourceIdentifiersInjective` holds, two different source names that both resolve get different
identifiers. -/
theorem Context.SourceIdentifiersInjective.identifiers_ne
    {context : Context}
    (injective : context.SourceIdentifiersInjective)
    {left right : String}
    {leftIdentifier rightIdentifier : Clight.Ident}
    (names_ne : left ≠ right)
    (leftResolved :
      context.identifier left = some leftIdentifier)
    (rightResolved :
      context.identifier right = some rightIdentifier) :
    leftIdentifier ≠ rightIdentifier := by
  intro identifiers_eq
  subst rightIdentifier
  exact names_ne (injective leftResolved rightResolved)

/-- The failures of the Surface-C to Clight lowering. -/
inductive Error where
  | missingIdentifier (name : String)
  | missingFreshIdentifier (index : Nat)
  | missingNamedType (name : String)
  | unsupportedLongWidth (bits : Nat)
  | unsupportedLongLongWidth (bits : Nat)
  | unsupportedPointerWidth (bits : Nat)
  | incompleteArrayType
  | literalTypeMismatch
      (value : Nat)
      (suffix : Surface.IntegerSuffix)
      (annotated : Surface.CType)
      (inferred : Option Surface.CType)
  | missingLocal (name : String)
  | duplicateLocal (name : String)
  | addressOfTemporary (name : String)
  | expectedLValue (actual : Surface.Expr)
  | expectedFunctionType (actual : Surface.CType)
  | voidValue
  | unsupportedShortCircuit (operation : Surface.BinaryOperation)
  | unsupportedInitializer
  | unsupportedStorage (storage : Surface.StorageClass)
  | expectedArray (actual : Surface.CType)
  | arrayLengthMismatch (declared actual : Nat)
  | unnamedParameter
  | missingObjectSize (name : String)
  | missingGlobalInitializer (name : String)
  | conflictingHeaderDeclaration (name : String)
  | unsupportedExternalItem
  | duplicateGlobalIdentifier
  /-- Assembly found direct calls of these identifiers, which name no global definition. -/
  | unresolvedCall (callees : List Clight.Ident)
  /--
  The initializers of lowered variables take the addresses of these identifiers, which name no
  definition of the lowered translation unit.
  -/
  | unresolvedAddress (identifiers : List Clight.Ident)
  deriving Repr

/-- A lowering result: a value of type `α` or an `Error`. -/
abbrev Result (α : Type) := Except Error α

/-- The 32-bit Clight `int` type with the given signedness. -/
def intType (signedness : Clight.Signedness) : Clight.CType :=
  .int .i32 signedness Clight.noAttr

/-- The 8-bit Clight `char` type with the given signedness. -/
def charType (signedness : Clight.Signedness) : Clight.CType :=
  .int .i8 signedness Clight.noAttr

/-- The Clight pointer type to `element`, without attributes. -/
def pointerType (element : Clight.CType) : Clight.CType :=
  .pointer element Clight.noAttr

/-- The Clight type of `size_t`: `unsigned int` on a 32-bit target, `unsigned long` on a 64-bit target, and an
`unsupportedPointerWidth` error otherwise. -/
def sizeType (context : Context) : Result Clight.CType :=
  if context.target.pointerBits = 32 then
    pure (intType .unsigned)
  else if context.target.pointerBits = 64 then
    pure (.long .unsigned Clight.noAttr)
  else
    throw (.unsupportedPointerWidth context.target.pointerBits)

/--
The calling convention CompCert gives a function type without a prototype, `cc_unproto`
(`{| cc_vararg := None; cc_unproto := true; cc_structret := false |}`).
-/
def unprototypedCallingConvention : Clight.CallingConvention :=
  { unprototyped := true }

mutual

/-- The Clight type of a Surface-C type; fails on incomplete arrays, missing named types, and unsupported `long`,
`long long` or pointer widths. -/
def ofType (context : Context) : Surface.CType → Result Clight.CType
  | .void => pure .void
  -- `C2C.convertIkind` translates `_Bool` to `Tint IBool Unsigned`.
  | .bool => pure (.int .ibool .unsigned Clight.noAttr)
  | .char signedness =>
      pure (charType signedness)
  | .int signedness =>
      pure (intType signedness)
  | .long signedness =>
      if context.target.integers.longBits = 32 then
        pure (intType signedness)
      else if context.target.integers.longBits = 64 then
        pure (.long signedness Clight.noAttr)
      else
        throw (.unsupportedLongWidth context.target.integers.longBits)
  | .longLong signedness =>
      if context.target.integers.longLongBits = 64 then
        pure (.long signedness Clight.noAttr)
      else
        throw
          (.unsupportedLongLongWidth
            context.target.integers.longLongBits)
  | .uint8 =>
      pure (.int .i8 .unsigned Clight.noAttr)
  | .uint16 =>
      pure (.int .i16 .unsigned Clight.noAttr)
  | .uint32 =>
      pure (intType .unsigned)
  | .uint64 =>
      pure (.long .unsigned Clight.noAttr)
  | .size =>
      sizeType context
  | .float32 =>
      pure (.float .f32 Clight.noAttr)
  | .float64 =>
      pure (.float .f64 Clight.noAttr)
  | .leanObject =>
      pure context.leanObjectType
  | .named name => do
      let some type := context.namedType name
        | throw (.missingNamedType name)
      pure type
  | .pointer element => do
      pure (pointerType (← ofType context element))
  | .array _ none =>
      throw .incompleteArrayType
  | .array element (some length) => do
      pure (.array (← ofType context element)
        (Int.ofNat length) Clight.noAttr)
  | .function result arguments => do
      pure (.function
        (← ofTypes context arguments)
        (← ofType context result)
        Clight.defaultCallingConvention)
  | .unprototypedFunction result => do
      pure (.function [] (← ofType context result)
        unprototypedCallingConvention)

termination_by type => 4 * sizeOf type + 1
decreasing_by all_goals decreasing_tactic

/-- The Clight types of a list of Surface-C types, in order. -/
def ofTypes (context : Context) :
    List Surface.CType → Result (List Clight.CType)
  | [] =>
      pure []
  | type :: types => do
      pure ((← ofType context type) :: (← ofTypes context types))

termination_by types => 4 * sizeOf types
decreasing_by all_goals decreasing_tactic

end

/-- `ofTypes context types` equals `types.mapM (ofType context)`. -/
theorem ofTypes_eq_mapM
    (context : Context)
    (types : List Surface.CType) :
    ofTypes context types = types.mapM (ofType context) := by
  induction types with
  | nil =>
      simp [ofTypes]
  | cons type types inductionHypothesis =>
      simp [ofTypes, inductionHypothesis]

/-- The Clight unary operator of a Surface-C unary operator. -/
def ofUnaryOperation : Surface.UnaryOperation → Clight.UnaryOperation
  | .logicalNot => .notBool
  | .bitwiseNot => .notInt
  | .negate => .neg

/-- The Clight binary operator of a Surface-C binary operator, or `none` for the short-circuit operators `&&` and
`||`. -/
def ofBinaryOperation : Surface.BinaryOperation → Option Clight.BinaryOperation
  | .add => some .add
  | .subtract => some .sub
  | .multiply => some .mul
  | .divide => some .div
  | .modulo => some .mod
  | .shiftLeft => some .shiftLeft
  | .shiftRight => some .shiftRight
  | .bitwiseAnd => some .and
  | .bitwiseOr => some .or
  | .bitwiseXor => some .xor
  | .equal => some .equal
  | .notEqual => some .notEqual
  | .less => some .less
  | .lessEqual => some .lessEqual
  | .greater => some .greater
  | .greaterEqual => some .greaterEqual
  | .logicalAnd
  | .logicalOr => none

/-- The Clight array type backing a string literal: target `char` elements, one per UTF-8 byte plus the terminating
zero. -/
def stringArrayType (context : Context) (value : String) : Clight.CType :=
  .array
    (charType context.target.charSignedness)
    (Int.ofNat (value.utf8ByteSize + 1))
    Clight.noAttr

/-- The Clight type `char *` with the target's `char` signedness. -/
def stringPointerType (context : Context) : Clight.CType :=
  pointerType (charType context.target.charSignedness)

/-- The CompCert external type of a Clight argument type; pointers, arrays, functions, structs and unions map to
`pointer`. -/
def argumentExternalType : Clight.CType → Clight.ExternalType
  | .void => .void
  | .int .i32 _ _ => .int
  | .int .i8 .signed _ => .int8Signed
  | .int .i8 .unsigned _ => .int8Unsigned
  | .int .i16 .signed _ => .int16Signed
  | .int .i16 .unsigned _ => .int16Unsigned
  | .int .ibool _ _ => .bool
  | .long _ _ => .long
  | .float .f32 _ => .single
  | .float .f64 _ => .float
  | .pointer ..
  | .array ..
  | .function ..
  | .struct ..
  | .union .. => .pointer

/-- The CompCert external type of a Clight return type; pointers map to `pointer`, and arrays, functions, structs and
unions map to `void`. -/
def returnExternalType : Clight.CType → Clight.ExternalType
  | .void => .void
  | .int .i32 _ _ => .int
  | .int .i8 .signed _ => .int8Signed
  | .int .i8 .unsigned _ => .int8Unsigned
  | .int .i16 .signed _ => .int16Signed
  | .int .i16 .unsigned _ => .int16Unsigned
  | .int .ibool _ _ => .bool
  | .long _ _ => .long
  | .float .f32 _ => .single
  | .float .f64 _ => .float
  | .pointer .. => .pointer
  | .array ..
  | .function ..
  | .struct ..
  | .union .. => .void

/-- The CompCert signature with the external types of `arguments` and `result` and the given calling convention. -/
def externalSignature
    (arguments : List Clight.CType)
    (result : Clight.CType)
    (callingConvention : Clight.CallingConvention :=
      Clight.defaultCallingConvention) :
    Clight.Signature where
  arguments := arguments.map argumentExternalType
  result := returnExternalType result
  callingConvention := callingConvention

/-- The UTF-8 bytes of `"malloc"`, a list literal that `utf8_bytes%` computes from the string literal
(`Utf8.bytes "malloc"`, checked in `externalFunction_eq`). -/
def mallocBytes : List UInt8 := utf8_bytes% "malloc"

/-- The UTF-8 bytes of `"free"`, a list literal that `utf8_bytes%` computes from the string literal
(`Utf8.bytes "free"`, checked in `externalFunction_eq`). -/
def freeBytes : List UInt8 := utf8_bytes% "free"

/-- The UTF-8 bytes of the builtin prefix `"__builtin_"`, a list literal that `utf8_bytes%` computes from the
string literal (`Utf8.bytes "__builtin_"`, checked in `externalFunction_eq`). -/
def builtinPrefixBytes : List UInt8 := utf8_bytes% "__builtin_"

/-- The CompCert external function for a called name: `malloc`, `free`, a builtin when the name starts with `__builtin_`
and `context.isBuiltinFunction` accepts it, and an ordinary external function otherwise. The UTF-8 bytes of the name
are computed once and compared with the bytes of the literals (`mallocBytes`, `freeBytes`, and `builtinPrefixBytes` with
as many first bytes of the name), all three by the decidable equality of byte lists; `externalFunction_eq` is the same
function with the string comparisons. -/
def externalFunction (context : Context)
    (name : String) (signature : Clight.Signature) :
    Clight.ExternalFunction :=
  let nameBytes := Utf8.bytes name
  if nameBytes = mallocBytes then
    .malloc
  else if nameBytes = freeBytes then
    .free
  else if decide (nameBytes.take builtinPrefixBytes.length = builtinPrefixBytes) &&
      context.isBuiltinFunction name then
    .builtin name signature
  else
    .external name signature

/-- `externalFunction` with the string comparisons `name = "malloc"`, `name = "free"` and `String.startsWith`: the
byte comparisons are `Utf8.bytes_inj` and `Utf8.startsWith_eq` at the bytes of the three literals. Proofs that unfold
`externalFunction` rewrite with this equation. -/
theorem externalFunction_eq (context : Context) (name : String) (signature : Clight.Signature) :
    externalFunction context name signature =
      if name = "malloc" then
        .malloc
      else if name = "free" then
        .free
      else if name.startsWith "__builtin_" &&
          context.isBuiltinFunction name then
        .builtin name signature
      else
        .external name signature := by
  have bytesEq : ∀ literal bytes, Utf8.bytes literal = bytes → (Utf8.bytes name = bytes ↔ name = literal) := by
    rintro literal _ rfl
    exact Utf8.bytes_inj
  have prefixEq : decide ((Utf8.bytes name).take builtinPrefixBytes.length = builtinPrefixBytes) =
      name.startsWith "__builtin_" := by
    rw [← Utf8.startsWith_eq, Utf8.startsWith,
      show Utf8.bytes "__builtin_" = builtinPrefixBytes by decide +kernel]
  simp only [externalFunction, bytesEq "malloc" mallocBytes (by decide +kernel),
    bytesEq "free" freeBytes (by decide +kernel), prefixEq]

/-- The `int8` initializers of a string literal: its UTF-8 bytes followed by a terminating zero. -/
def stringInitializers (value : String) : List Clight.InitData :=
  value.toUTF8.data.toList.map
      (fun byte => .int8 (UInt32.ofNat byte.toNat)) ++
    [.int8 0]

/-- The exact immutable global-variable record backing a generated C string. -/
def stringGlobalDefinition
    (context : Context)
    (value : String) : Clight.GlobVar Clight.CType where
  info := stringArrayType context value
  initializers := stringInitializers value
  readonly := true
  volatile := false

/-- The pair of `identifier` and the read-only global variable backing the string `value`. -/
def stringGlobal (context : Context) (identifier : Clight.Ident)
    (value : String) : Clight.Ident × Clight.GlobDef :=
  (identifier,
    .variable (stringGlobalDefinition context value))

/-- The table of generated string literals: the next string index and the registered literal-identifier pairs. -/
structure StringTable where
  nextIndex : Nat := 1
  entries : List (String × Clight.Ident) := []

/-- The state of the checked lowering: the next fresh-temporary index, the local-binding stack, the declared automatic
variables and temporaries, the string table, and the newly generated strings. -/
structure State where
  nextFresh : Nat := 0
  locals : List LocalBinding := []
  variables : List (Clight.Ident × Clight.CType) := []
  temporaries : List (Clight.Ident × Clight.CType) := []
  stringTable : StringTable := {}
  newStrings : List (String × Clight.Ident) := []

/-- The lowering monad: state over `State` with failures in `Error`. -/
abbrev LowerM (α : Type) := StateT State (Except Error) α

/-- A lowered expression: the Clight setup statements to run first and the resulting Clight expression. -/
structure LoweredExpr where
  setup : List Clight.Statement
  value : Clight.Expr

/-- A lowered l-value: a Clight expression to assign to, or a Clight temporary identifier. -/
inductive LValue where
  | variable (value : Clight.Expr)
  | temporary (identifier : Clight.Ident)
  deriving Repr

/-- The Clight identifier allocated for a source name in `context`, failing with `missingIdentifier` if there is
none. -/
def resolveIdentifier (context : Context)
    (name : String) : LowerM Clight.Ident := do
  let some identifier := context.identifier name
    | throw (.missingIdentifier name)
  pure identifier

/--
Successful immutable identifier resolution returns the context allocation and
does not change checked-lowering state.
-/
theorem resolveIdentifier_success
    {context : Context}
    {name : String}
    {identifier : Clight.Ident}
    {initialState finalState : State}
    (lowered :
      (resolveIdentifier context name).run initialState =
        .ok (identifier, finalState)) :
    context.identifier name = some identifier ∧
      finalState = initialState := by
  simp [resolveIdentifier] at lowered
  split at lowered
  · cases lowered
    exact ⟨by assumption, rfl⟩
  · cases lowered

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The local lookup compares source names by their UTF-8 bytes (`Utf8.decEq`, which is `instDecidableEqString` by
`Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide `String.decEq`. -/

/-- The first binding with source name `name` in a list of local bindings, if any. -/
def findLocal? (name : String) : List LocalBinding → Option LocalBinding
  | [] => none
  | binding :: bindings =>
      if binding.sourceName = name then some binding
      else findLocal? name bindings

end ByteComparisons

/--
A successful local lookup returns a binding carrying the queried Surface-C
source name.
-/
theorem findLocal?_sourceName_eq
    {name : String}
    {bindings : List LocalBinding}
    {binding : LocalBinding}
    (resolved :
      findLocal? name bindings = some binding) :
    binding.sourceName = name := by
  induction bindings with
  | nil =>
      simp [findLocal?] at resolved
  | cons head tail inductionHypothesis =>
      simp only [findLocal?] at resolved
      split at resolved
      · cases resolved
        assumption
      · exact inductionHypothesis resolved

/-- The current local binding for `name`, failing with `missingLocal` if there is none. -/
def getLocal (name : String) : LowerM LocalBinding := do
  let some binding := findLocal? name (← get).locals
    | throw (.missingLocal name)
  pure binding

/--
Every local binding in a lowering state carries the atom allocated for its
source C name.
-/
def State.SourceIdentifiersAgree
    (context : Context)
    (state : State) : Prop :=
  ∀ {name : String} {binding : LocalBinding},
    findLocal? name state.locals = some binding →
    context.identifier name = some binding.identifier

/-- Push `binding` onto the local stack, failing with `duplicateLocal` if its source name is already bound. -/
def addLocal (binding : LocalBinding) : LowerM Unit := do
  if (findLocal? binding.sourceName (← get).locals).isSome then
    throw (.duplicateLocal binding.sourceName)
  modify fun state => { state with locals := binding :: state.locals }

/--
The automatic-variable list `variables` with `entry` added in front, unless `variables` already
has an entry of the same identifier and type. Two declarations of one source name have disjoint
lifetimes (`addLocal` rejects a declaration of a bound name), so they share one Clight variable.
The names stay distinct only when `variables` has distinct names and every declaration of an
identifier has the same type: an identifier declared again at another type is added as a second
entry with the same name. Identifiers are compared by their numbers `Clight.Positive.toNat` (two
numbers compare in one step), not by `==` on `Clight.Positive`, which compares two names bit by bit
at each of the `n ^ 2 / 2` pairs of a function with `n` variables. The compiled code runs
`addVariableByBits` (`addVariable_eq_addVariableByBits`).
-/
def addVariable (entry : Clight.Ident × Clight.CType)
    (variables : List (Clight.Ident × Clight.CType)) : List (Clight.Ident × Clight.CType) :=
  if variables.any fun listed =>
      listed.1.toNat == entry.1.toNat && Source.Claim.typeBeq listed.2 entry.2 then
    variables
  else
    entry :: variables

/-- A variable is listed by `addVariable entry variables` exactly when it is `entry` or is listed
by `variables`. -/
theorem mem_addVariable {entry listed : Clight.Ident × Clight.CType}
    {variables : List (Clight.Ident × Clight.CType)} :
    listed ∈ addVariable entry variables ↔ listed = entry ∨ listed ∈ variables := by
  unfold addVariable
  split
  · rename_i shared
    obtain ⟨found, member, same⟩ := List.any_eq_true.mp shared
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    have found_eq : found = entry :=
      Prod.ext (Clight.Positive.toNat_injective same.1) (Source.Claim.eq_of_typeBeq same.2)
    subst found_eq
    constructor
    · exact Or.inr
    · rintro (rfl | listedMember)
      · exact member
      · exact listedMember
  · simp

/-- `addVariable` adds `entry` in front of a list that does not list it. -/
theorem addVariable_of_not_mem {entry : Clight.Ident × Clight.CType}
    {variables : List (Clight.Ident × Clight.CType)} (fresh : entry ∉ variables) :
    addVariable entry variables = entry :: variables := by
  unfold addVariable
  split
  · rename_i shared
    obtain ⟨found, member, same⟩ := List.any_eq_true.mp shared
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    have found_eq : found = entry :=
      Prod.ext (Clight.Positive.toNat_injective same.1) (Source.Claim.eq_of_typeBeq same.2)
    subst found_eq
    exact absurd member fresh
  · rfl

/--
`addVariable` with the identifiers compared by their constructors (the decidable equality of
`Clight.Positive`), which the compiled code runs in place of `addVariable`
(`addVariable_eq_addVariableByBits`, `@[csimp]`): a comparison stops at the first bit where the
two identifiers differ and builds no number, where `Clight.Positive.toNat` builds the numbers of
both identifiers bit by bit at each of the `n ^ 2 / 2` pairs. The kernel evaluates `addVariable`.
-/
def addVariableByBits (entry : Clight.Ident × Clight.CType)
    (variables : List (Clight.Ident × Clight.CType)) : List (Clight.Ident × Clight.CType) :=
  if variables.any fun listed =>
      decide (listed.1 = entry.1) && Source.Claim.typeBeq listed.2 entry.2 then
    variables
  else
    entry :: variables

/-- `addVariable` is `addVariableByBits`: `Clight.Positive.toNat` is injective
(`Clight.Positive.toNat_injective`). -/
@[csimp] theorem addVariable_eq_addVariableByBits : @addVariable = @addVariableByBits := by
  funext entry variables
  have same : ∀ listed : Clight.Ident × Clight.CType,
      (listed.1.toNat == entry.1.toNat) = decide (listed.1 = entry.1) := by
    intro listed
    by_cases equal : listed.1 = entry.1
    · simp [equal]
    · have different : listed.1.toNat ≠ entry.1.toNat :=
        fun numbers => equal (Clight.Positive.toNat_injective numbers)
      simp [equal, different]
  simp only [addVariable, addVariableByBits, same]

/-- Add `binding` as a local and record it in the automatic-variable list (`addVariable`) or the
temporary list, according to its kind. -/
def addDeclaredLocal (binding : LocalBinding) : LowerM Unit := do
  addLocal binding
  match binding.kind with
  | .variable =>
      modify fun state =>
        { state with
          variables := addVariable (binding.identifier, binding.type) state.variables }
  | .temporary =>
      modify fun state =>
        { state with
          temporaries := (binding.identifier, binding.type) ::
            state.temporaries }

/--
A successful local insertion records that the source name was previously
absent and pushes `binding` on the local-binding stack, leaving the rest of
the state unchanged.
-/
private theorem addLocal_run_eq
    {binding : LocalBinding}
    {initialState finalState : State}
    (lowered :
      (addLocal binding).run initialState =
        .ok ((), finalState)) :
    findLocal? binding.sourceName initialState.locals = none ∧
      finalState = { initialState with locals := binding :: initialState.locals } := by
  simp [addLocal, getThe, MonadState.get, MonadStateOf.get,
    MonadExcept.throw, MonadExceptOf.throw, throwThe, modify,
    MonadState.modifyGet, MonadStateOf.modifyGet,
    StateT.get, StateT.run, StateT.bind,
    Bind.bind, Pure.pure, Except.bind, Except.pure] at lowered
  split at lowered
  · simp [StateT.lift, StateT.bind,
      Bind.bind, Except.bind] at lowered
  · simp [StateT.modifyGet, Pure.pure, Except.pure] at lowered
    cases lowered
    simp_all

/--
A successful local insertion records that the source name was previously
absent and gives the exact resulting local-binding stack.
-/
theorem addLocal_success
    {binding : LocalBinding}
    {initialState finalState : State}
    (lowered :
      (addLocal binding).run initialState =
        .ok ((), finalState)) :
    findLocal? binding.sourceName initialState.locals = none ∧
      finalState.locals = binding :: initialState.locals := by
  obtain ⟨absent, rfl⟩ := addLocal_run_eq lowered
  exact ⟨absent, rfl⟩

/--
Adding a source local changes only the local-binding stack; the accumulated
Clight automatic-variable list is unchanged.
-/
theorem addLocal_preserves_variables
    {binding : LocalBinding}
    {initialState finalState : State}
    (lowered :
      (addLocal binding).run initialState =
        .ok ((), finalState)) :
    finalState.variables = initialState.variables := by
  obtain ⟨-, rfl⟩ := addLocal_run_eq lowered
  rfl

/--
A successfully inserted local resolves to its exact binding.
-/
theorem addLocal_resolves
    {binding : LocalBinding}
    {initialState finalState : State}
    (lowered :
      (addLocal binding).run initialState =
        .ok ((), finalState)) :
    findLocal? binding.sourceName finalState.locals =
      some binding := by
  have result := addLocal_success lowered
  rw [result.2]
  simp [findLocal?]

/--
A successful declared-local insertion records that the source name was
previously absent and gives the exact resulting local-binding stack.
-/
theorem addDeclaredLocal_success
    {binding : LocalBinding}
    {initialState finalState : State}
    (lowered :
      (addDeclaredLocal binding).run initialState =
        .ok ((), finalState)) :
    findLocal? binding.sourceName initialState.locals = none ∧
      finalState.locals = binding :: initialState.locals := by
  rw [addDeclaredLocal, StateT.run_bind] at lowered
  cases hlocal :
      (addLocal binding).run initialState with
  | error error =>
      rw [hlocal] at lowered
      cases lowered
  | ok result =>
      rcases result with ⟨⟨⟩, localState⟩
      rw [hlocal] at lowered
      have inserted := addLocal_success hlocal
      cases kind_eq : binding.kind
      · simp [kind_eq, modify, MonadState.modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet,
          StateT.run, Pure.pure, Except.pure] at lowered
        cases lowered
        exact inserted
      · simp [kind_eq, modify, MonadState.modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet,
          StateT.run, Pure.pure, Except.pure] at lowered
        cases lowered
        exact inserted

/--
Inserting an automatic variable adds its exact checked pair to the accumulated Clight
automatic-variable list by `addVariable`.
-/
theorem addDeclaredLocal_variable_success
    {binding : LocalBinding}
    {initialState finalState : State}
    (hkind :
      binding.kind = .variable)
    (lowered :
      (addDeclaredLocal binding).run initialState =
        .ok ((), finalState)) :
    finalState.variables =
      addVariable (binding.identifier, binding.type) initialState.variables := by
  rw [addDeclaredLocal, StateT.run_bind] at lowered
  cases hlocal :
      (addLocal binding).run initialState with
  | error error =>
      rw [hlocal] at lowered
      cases lowered
  | ok result =>
      rcases result with ⟨⟨⟩, localState⟩
      rw [hlocal] at lowered
      have localVariables :=
        addLocal_preserves_variables hlocal
      simp [hkind, modify, MonadState.modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet,
        StateT.run, Pure.pure, Except.pure] at lowered
      cases lowered
      change
        addVariable (binding.identifier, binding.type) localState.variables =
          addVariable (binding.identifier, binding.type) initialState.variables
      rw [localVariables]

/--
A successfully inserted declaration resolves to its exact local binding.
-/
theorem addDeclaredLocal_resolves
    {binding : LocalBinding}
    {initialState finalState : State}
    (lowered :
      (addDeclaredLocal binding).run initialState =
        .ok ((), finalState)) :
    findLocal? binding.sourceName finalState.locals =
      some binding := by
  have result := addDeclaredLocal_success lowered
  rw [result.2]
  simp [findLocal?]

/--
Adding a distinct declared local preserves every successful lookup already in
the lowering state.
-/
theorem addDeclaredLocal_preserves_local
    {binding existing : LocalBinding}
    {name : String}
    {initialState finalState : State}
    (lowered :
      (addDeclaredLocal binding).run initialState =
        .ok ((), finalState))
    (resolved :
      findLocal? name initialState.locals = some existing) :
    findLocal? name finalState.locals = some existing := by
  have insertion := addDeclaredLocal_success lowered
  have names_ne : binding.sourceName ≠ name := by
    intro names_eq
    subst name
    rw [insertion.1] at resolved
    cases resolved
  rw [insertion.2]
  simp [findLocal?, names_ne, resolved]

/-- Allocate a temporary of Clight type `type` at the next fresh index: resolve its identifier, advance the index and
record the temporary; fails with `missingFreshIdentifier` if the index has no identifier. -/
def freshTemporary (context : Context)
    (type : Clight.CType) : LowerM Clight.Ident := do
  let state ← get
  let some identifier := context.freshIdentifier state.nextFresh
    | throw (.missingFreshIdentifier state.nextFresh)
  set {
    state with
    nextFresh := state.nextFresh + 1
    temporaries := (identifier, type) :: state.temporaries
  }
  pure identifier

/--
The atom-table fact needed to allocate the next temporary. Its final state is
the exact state update performed by `freshTemporary`, rather than independent
boundary data.
-/
structure FreshTemporaryCertificate
    (context : Context)
    (state : State)
    (type : Clight.CType) where
  identifier : Clight.Ident
  identifierResolution :
    context.freshIdentifier state.nextFresh = some identifier

/-- The state after `freshTemporary` allocates the certified identifier: the fresh index is advanced and the temporary
is recorded with `type`. -/
def FreshTemporaryCertificate.finalState
    {context : Context}
    {state : State}
    {type : Clight.CType}
    (certificate : FreshTemporaryCertificate context state type) :
    State :=
  {
    state with
    nextFresh := state.nextFresh + 1
    temporaries := (certificate.identifier, type) :: state.temporaries
  }

/--
An atom-table certificate determines the exact result and state transition of
the temporary allocator.
-/
theorem FreshTemporaryCertificate.lower
    {context : Context}
    {state : State}
    {type : Clight.CType}
    (certificate : FreshTemporaryCertificate context state type) :
    (freshTemporary context type).run state =
      .ok (certificate.identifier, certificate.finalState) := by
  simp [freshTemporary, certificate.identifierResolution, finalState]
  rfl

/--
Recover the exact atom-table certificate and state update from a successful
temporary allocation.
-/
theorem FreshTemporaryCertificate.ofLowering
    {context : Context}
    {initialState finalState : State}
    {type : Clight.CType}
    {identifier : Clight.Ident}
    (lowering :
      (freshTemporary context type).run initialState =
        .ok (identifier, finalState)) :
    ∃ certificate : FreshTemporaryCertificate context initialState type,
      certificate.identifier = identifier ∧
        certificate.finalState = finalState := by
  cases resolution :
      context.freshIdentifier initialState.nextFresh with
  | none =>
      simp [freshTemporary, resolution] at lowering
      change
        (Except.error
            (.missingFreshIdentifier initialState.nextFresh) :
          Except Error (Clight.Ident × State)) =
          .ok (identifier, finalState)
        at lowering
      cases lowering
  | some actualIdentifier =>
      let certificate :
          FreshTemporaryCertificate context initialState type := {
        identifier := actualIdentifier
        identifierResolution := resolution
      }
      have computation :
          (freshTemporary context type).run initialState =
            .ok (certificate.identifier, certificate.finalState) :=
        certificate.lower
      have outputShape :
          (certificate.identifier, certificate.finalState) =
            (identifier, finalState) :=
        Except.ok.inj (computation.symm.trans lowering)
      exact
        ⟨certificate, congrArg Prod.fst outputShape,
          congrArg Prod.snd outputShape⟩

/-- Allocating a fresh Clight temporary does not change source-local bindings. -/
theorem freshTemporary_preserves_locals
    (context : Context)
    (type : Clight.CType)
    (initialState finalState : State)
    (identifier : Clight.Ident)
    (lowered :
      (freshTemporary context type).run initialState =
        .ok (identifier, finalState)) :
    finalState.locals = initialState.locals := by
  simp [freshTemporary] at lowered
  split at lowered
  · cases lowered
    rfl
  · cases lowered

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The string-table lookup compares string values by their UTF-8 bytes (`Utf8.decEq`, which is `instDecidableEqString`
by `Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide `String.decEq`. -/

/-- The identifier of the global backing the string literal `value`: an existing string-table entry, or else the
resolved identifier of `__stringlit_N` for the next string index `N`, recorded as a new entry and a new string. -/
def registerString (context : Context)
    (value : String) : LowerM Clight.Ident := do
  if let some (_, identifier) :=
      (← get).stringTable.entries.find?
        (fun entry => entry.1 == value) then
    pure identifier
  else
    let state ← get
    let identifier ← resolveIdentifier context
      ("__stringlit_" ++ toString state.stringTable.nextIndex)
    set {
      state with
      stringTable := {
        nextIndex := state.stringTable.nextIndex + 1
        entries := (value, identifier) :: state.stringTable.entries
      }
      newStrings := (value, identifier) :: state.newStrings
    }
    pure identifier

end ByteComparisons

/-- The Clight expression of a local binding: a Clight variable for a stack variable and a Clight temporary for a
temporary. -/
def localExpr (binding : LocalBinding) : Clight.Expr :=
  match binding.kind with
  | .variable => .variable binding.identifier binding.type
  | .temporary => .tempVariable binding.identifier binding.type

/-- Decay an array-typed Clight expression to its address, typed as a pointer to the element type; other expressions are
unchanged. -/
def decayArray (value : Clight.Expr) : Clight.Expr :=
  match value.typeOf with
  | .array element _ _ =>
      .addressOf value (pointerType element)
  | _ =>
      value

/-- The Clight constant for an integer literal; fails with `literalTypeMismatch` unless the type inferred from the value
and suffix is `int`, `long` or `long long` and equals the annotated type. -/
def integerExprResult (context : Context) (value : Nat)
    (suffix : Surface.IntegerSuffix) (annotated : Surface.CType) :
    Result Clight.Expr := do
  let inferred :=
    Surface.integerLiteralType context.target.integers value suffix
  let annotationMatches :=
    match inferred, annotated with
    | some (.int inferredSignedness), .int annotatedSignedness =>
        inferredSignedness == annotatedSignedness
    | some (.long inferredSignedness), .long annotatedSignedness =>
        inferredSignedness == annotatedSignedness
    | some (.longLong inferredSignedness),
        .longLong annotatedSignedness =>
        inferredSignedness == annotatedSignedness
    | _, _ => false
  if !annotationMatches then
    throw (.literalTypeMismatch value suffix annotated inferred)
  let type ← ofType context annotated
  match annotated with
  | .int _ =>
      pure (.constInt (UInt32.ofNat value) type)
  | .long _ =>
      if context.target.integers.longBits = 64 then
        pure (.constLong (UInt64.ofNat value) type)
      else
        pure (.constInt (UInt32.ofNat value) type)
  | .longLong _ =>
      pure (.constLong (UInt64.ofNat value) type)
  | _ =>
      throw (.literalTypeMismatch value suffix annotated inferred)

/-- `integerExprResult` lifted into the lowering monad. -/
def integerExpr (context : Context) (value : Nat)
    (suffix : Surface.IntegerSuffix) (annotated : Surface.CType) :
    LowerM Clight.Expr :=
  StateT.lift (integerExprResult context value suffix annotated)

mutual

/-- Lower a Surface-C expression to Clight setup statements and a value; a call is placed in a fresh temporary behind
its setup statements, and a `void` call fails with `voidValue`. -/
def lowerExpr (context : Context) :
    Surface.Expr → LowerM LoweredExpr
  | .local name _ => do
      let binding ← getLocal name
      pure { setup := [], value := decayArray (localExpr binding) }
  | .global name type => do
      let identifier ← resolveIdentifier context name
      let type' ← ofType context type
      pure {
        setup := []
        value := decayArray (.variable identifier type')
      }
  | .integer value suffix type => do
      pure { setup := [], value := ← integerExpr context value suffix type }
  | .string value charSignedness => do
      if charSignedness != context.target.charSignedness then
        throw (.literalTypeMismatch 0 .none
          (.char charSignedness)
          (some (.char context.target.charSignedness)))
      let identifier ← registerString context value
      let array :=
        Clight.Expr.variable identifier (stringArrayType context value)
      pure {
        setup := []
        value := .addressOf array (stringPointerType context)
      }
  | .call function arguments type => do
      match type with
      | .void =>
        throw .voidValue
      | _ =>
          let loweredFunction ← lowerExpr context function
          let loweredArguments ← lowerExprList context arguments
          let resultType ← ofType context type
          let result ← freshTemporary context resultType
          pure {
            setup :=
              loweredFunction.setup ++ loweredArguments.1 ++
                [.call (some result) loweredFunction.value
                  loweredArguments.2]
            value := .tempVariable result resultType
          }
  | .cast type value => do
      let lowered ← lowerExpr context value
      pure {
        setup := lowered.setup
        value := .cast lowered.value (← ofType context type)
      }
  | .addressOf value type => do
      let lowered ← lowerLValue context value
      match lowered.2 with
      | .variable expression =>
          pure {
            setup := lowered.1
            value := .addressOf expression (← ofType context type)
          }
      | .temporary _ =>
          match value with
          | .local name _ => throw (.addressOfTemporary name)
          | _ => throw (.addressOfTemporary value.render)
  | .unary operation value type => do
      let lowered ← lowerExpr context value
      pure {
        setup := lowered.setup
        value := .unary (ofUnaryOperation operation) lowered.value
          (← ofType context type)
      }
  | .binary operation left right type => do
      let some operation' := ofBinaryOperation operation
        | throw (.unsupportedShortCircuit operation)
      let left' ← lowerExpr context left
      let right' ← lowerExpr context right
      pure {
        setup := left'.setup ++ right'.setup
        value := .binary operation' left'.value right'.value
          (← ofType context type)
      }
  | .binaryCompact operation left right type => do
      let some operation' := ofBinaryOperation operation
        | throw (.unsupportedShortCircuit operation)
      let left' ← lowerExpr context left
      let right' ← lowerExpr context right
      pure {
        setup := left'.setup ++ right'.setup
        value := .binary operation' left'.value right'.value
          (← ofType context type)
      }
  | .sizeOf measured type => do
      pure {
        setup := []
        value := .sizeOf
          (← ofType context measured)
          (← ofType context type)
      }
  | .subscript array index type => do
      let array' ← lowerExpr context array
      let index' ← lowerExpr context index
      let elementType ← ofType context type
      let pointer := pointerType elementType
      pure {
        setup := array'.setup ++ index'.setup
        value := .dereference
          (.binary .add array'.value index'.value pointer)
          elementType
      }
  | .parenthesized value =>
      lowerExpr context value

termination_by expression => 6 * sizeOf expression + 3
decreasing_by all_goals decreasing_tactic

/-- Lower a list of Surface-C expressions, concatenating their setup statements in order and collecting their values. -/
def lowerExprList (context : Context) :
    List Surface.Expr → LowerM (List Clight.Statement × List Clight.Expr)
  | [] => pure ([], [])
  | expression :: expressions => do
      let head ← lowerExpr context expression
      let tail ← lowerExprList context expressions
      pure (head.setup ++ tail.1, head.value :: tail.2)

termination_by expressions => 6 * sizeOf expressions + 2
decreasing_by all_goals decreasing_tactic

/-- Lower a Surface-C l-value (a local, a global, a subscript, or a parenthesized l-value) to setup statements and an
`LValue`; other expressions fail with `expectedLValue`. -/
def lowerLValue (context : Context) :
    Surface.Expr → LowerM (List Clight.Statement × LValue)
  | .local name _ => do
      let binding ← getLocal name
      match binding.kind with
      | .variable =>
          pure ([], .variable (localExpr binding))
      | .temporary =>
          pure ([], .temporary binding.identifier)
  | .global name type => do
      let identifier ← resolveIdentifier context name
      pure ([], .variable
        (.variable identifier (← ofType context type)))
  | .subscript array index type => do
      let array' ← lowerExpr context array
      let index' ← lowerExpr context index
      let elementType ← ofType context type
      let pointer := pointerType elementType
      pure
        (array'.setup ++ index'.setup,
          .variable <|
            .dereference
              (.binary .add array'.value index'.value pointer)
              elementType)
  | .parenthesized value =>
      lowerLValue context value
  | value =>
      throw (.expectedLValue value)

termination_by expression => 6 * sizeOf expression + 1
decreasing_by all_goals decreasing_tactic

end

end CertiLean.EmitC.ToClight

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/--
A lowering context resolves a concrete Clight identifier at every temporary
allocator index.
-/
structure FreshIdentifierSupply (context : Context) : Type where
  identifier : Nat → Clight.Ident
  identifierResolution :
    ∀ index, context.freshIdentifier index = some (identifier index)
  identifierInjective :
    Function.Injective identifier

namespace FreshIdentifierSupply

/--
Specialize a total identifier supply to the exact next temporary requested by
one lowering state.
-/
def certificate
    {context : Context}
    (supply : FreshIdentifierSupply context)
    (state : State)
    (type : Clight.CType) :
    FreshTemporaryCertificate context state type where
  identifier := supply.identifier state.nextFresh
  identifierResolution := supply.identifierResolution state.nextFresh

end FreshIdentifierSupply

end CertiLean.EmitC.ToClight

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions) and
the `else_eq` lemmas below. -/
attribute [local simp] CertiLean.EmitC.ToClight.decayArray
  CertiLean.EmitC.ToClight.integerExprResult._sparseCasesOn_1.else_eq
  CertiLean.EmitC.ToClight.integerExprResult._sparseCasesOn_2.else_eq
  CertiLean.EmitC.ToClight.integerExprResult._sparseCasesOn_3.else_eq
  CertiLean.EmitC.ToClight.integerExprResult._sparseCasesOn_4.else_eq CertiLean.EmitC.ToClight.localExpr
  CertiLean.EmitC.ToClight.pointerType
  CertiLean.EmitC.ToClight.stringInitializers
