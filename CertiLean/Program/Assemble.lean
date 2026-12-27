/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Function

/-!
# Assembly of the CompCert 3.18 program input

CompCert's C frontend prepends a fixed set of runtime helper declarations after
converting the preprocessed C translation unit. It also prepends string globals in
hash-table fold order and reverses the non-static definition order when it builds the
list of public names.

This module constructs the helper declarations transparently (`helperDefinitions`). The
header definitions and composites (`HeaderBoundary`) and the fold order of generated
string globals (`StringGlobalOrder`, a permutation of the globals found by expression
lowering) remain proof-carrying boundary inputs. `assemble` builds the
`Clight.ProgramInput` from these sections. It rejects duplicate definition names, and direct calls
(`directCallees`) in the lowered definitions of the functions whose prototypes the lowering drops
(`headerFunctionIdentifiers`, from `ToClight.headerFunctionNames`) that name no definition of the
program (`unresolvedHeaderCallees`), so a header that does not define such a function is rejected
for a unit that calls it. Its theorems give duplicate-free definition names, a definition for
every such callee (`assemble_exists_callee_mem`), the selected `main`, the composite types, and
membership of the lowered, string and header definitions. A lowered external declaration that the
header repeats with the same declaration is kept once (`withoutRepeatedDeclarations`, checked by
`externalDeclarationBEq`), as C and CompCert's linking allow. A header without the external
declarations that a lowered internal function defines at the same Clight type
(`HeaderBoundary.withoutDefined`) lets that definition replace them. The `FrontendHelpers`
namespace lists the exact `runtimeHelpers` of the pinned x86_64-linux target and assigns them
consecutive identifiers.
-/

@[expose] public section

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The result of program assembly: `ToClight.Result`, a value or a lowering `Error`. -/
abbrev Result := ToClight.Result

/-- A runtime helper that CompCert's C frontend declares: its name, Clight result type, and Clight argument types. -/
structure HelperType where
  name : String
  result : Clight.CType
  arguments : List Clight.CType

/-- The nineteen runtime helpers that CompCert's C frontend declares, in order, with their Clight types: the four
`__compcert_va_*` helpers and the fifteen `__compcert_i64_*` helpers. The size argument of
`__compcert_va_composite` has type `ToClight.sizeType context`, so the list fails with
`unsupportedPointerWidth` unless the target has 32-bit or 64-bit pointers. -/
def helperTypes (context : ToClight.Context) :
    Result (List HelperType) := do
  let int32 :=
    Clight.CType.int .i32 .signed Clight.noAttr
  let uint32 :=
    Clight.CType.int .i32 .unsigned Clight.noAttr
  let int64 :=
    Clight.CType.long .signed Clight.noAttr
  let uint64 :=
    Clight.CType.long .unsigned Clight.noAttr
  let float32 :=
    Clight.CType.float .f32 Clight.noAttr
  let float64 :=
    Clight.CType.float .f64 Clight.noAttr
  let voidPointer :=
    Clight.CType.pointer .void Clight.noAttr
  let size ← ToClight.sizeType context
  pure [
    ⟨"__compcert_va_int32", uint32, [voidPointer]⟩,
    ⟨"__compcert_va_int64", uint64, [voidPointer]⟩,
    ⟨"__compcert_va_float64", float64, [voidPointer]⟩,
    ⟨"__compcert_va_composite", voidPointer,
      [voidPointer, size]⟩,
    ⟨"__compcert_i64_dtos", int64, [float64]⟩,
    ⟨"__compcert_i64_dtou", uint64, [float64]⟩,
    ⟨"__compcert_i64_stod", float64, [int64]⟩,
    ⟨"__compcert_i64_utod", float64, [uint64]⟩,
    ⟨"__compcert_i64_stof", float32, [int64]⟩,
    ⟨"__compcert_i64_utof", float32, [uint64]⟩,
    ⟨"__compcert_i64_sdiv", int64, [int64, int64]⟩,
    ⟨"__compcert_i64_udiv", uint64, [uint64, uint64]⟩,
    ⟨"__compcert_i64_smod", int64, [int64, int64]⟩,
    ⟨"__compcert_i64_umod", uint64, [uint64, uint64]⟩,
    ⟨"__compcert_i64_shl", int64, [int64, int32]⟩,
    ⟨"__compcert_i64_shr", uint64, [uint64, int32]⟩,
    ⟨"__compcert_i64_sar", int64, [int64, int32]⟩,
    ⟨"__compcert_i64_smulh", int64, [int64, int64]⟩,
    ⟨"__compcert_i64_umulh", uint64, [uint64, uint64]⟩
  ]

set_option backward.match.sparseCases false in
/-- The Clight definition of a helper, at the identifier `context` gives its name (failing with `missingIdentifier`
when there is none): an external runtime function (`.runtime`) with the signature `ToClight.externalSignature` of its
types, its Clight argument and result types, and the default calling convention. -/
def lowerHelper (context : ToClight.Context)
    (helper : HelperType) :
    Result (Clight.Ident × Clight.GlobDef) := do
  let some identifier := context.identifier helper.name
    | throw (.missingIdentifier helper.name)
  let callingConvention := Clight.defaultCallingConvention
  let signature :=
    ToClight.externalSignature
      helper.arguments helper.result callingConvention
  pure (identifier,
    .function
      (.external
        (.runtime helper.name signature)
        helper.arguments helper.result callingConvention))

/-- The helper definitions that `assemble` puts first: `lowerHelper` applied to each entry of `helperTypes context`,
in order. It fails when `helperTypes` or some `lowerHelper` fails. -/
def helperDefinitions (context : ToClight.Context) :
    Result (List (Clight.Ident × Clight.GlobDef)) := do
  (← helperTypes context).mapM (lowerHelper context)

/--
Preprocessed declarations contributed by `lean/lean.h` and CompCert's initial
environment. Public names are listed in the same order as `definitions`.
-/
structure HeaderBoundary where
  compositeTypes : List Clight.CompositeDefinition
  definitions : List (Clight.Ident × Clight.GlobDef)
  publicInDefinitionOrder : List Clight.Ident

/--
The OCaml frontend stores string literals in a hash table. This certificate
permits the concrete fold order while proving that it contains exactly the
globals discovered by the checked expression lowering.
-/
structure StringGlobalOrder
    (generated : List (Clight.Ident × Clight.GlobDef)) where
  ordered : List (Clight.Ident × Clight.GlobDef)
  permutation : ordered.Perm generated

mutual

/--
The identifiers that the direct calls of `statement` name: the function expression of every
`call` in `statement` that is a variable. A call through any other expression names none.
-/
def directCallees : Clight.Statement → List Clight.Ident
  | .call _ (.variable callee _) _ => [callee]
  | .sequence first second => directCallees first ++ directCallees second
  | .ifThenElse _ thenBranch elseBranch =>
      directCallees thenBranch ++ directCallees elseBranch
  | .loop body increment => directCallees body ++ directCallees increment
  | .switch _ cases => labeledDirectCallees cases
  | .label _ body => directCallees body
  | _ => []

/-- The identifiers that the direct calls of the cases `cases` of a `switch` name. -/
def labeledDirectCallees : Clight.LabeledStatements → List Clight.Ident
  | .nil => []
  | .cons _ body tail => directCallees body ++ labeledDirectCallees tail

end

/-- The identifiers that the direct calls of the internal functions of `definitions` name. -/
def definitionCallees (definitions : List (Clight.Ident × Clight.GlobDef)) :
    List Clight.Ident :=
  definitions.flatMap fun
    | (_, .function (.internal function)) => directCallees function.body
    | _ => []

/--
The identifiers that `context` gives the names of `ToClight.headerFunctionNames`: the functions
whose prototypes `ToClight.lowerTranslationUnit` lowers to no external function, since a header
that defines them supplies their definition.
-/
def headerFunctionIdentifiers (context : ToClight.Context) : List Clight.Ident :=
  ToClight.headerFunctionNames.filterMap context.identifier

/--
The direct callees of the internal functions of `lowered` that are one of
`headerFunctionIdentifiers context` and name no definition of `definitions`: calls of a function
whose prototype the lowering dropped and that no definition supplies. Only the lowered
definitions are scanned, and each callee is compared with the short list
`headerFunctionIdentifiers context` before the definition names are searched, so the kernel
decides that this list is empty without unfolding the header bodies. Callees that are not header
functions are not checked: library programs assembled with `RuntimeHeaderClight.build` or
`Clight1.RuntimeHeader.build` call the initializers of the imported modules (`initialize_Init`
and others), which these headers do not declare.
-/
def unresolvedHeaderCallees (context : ToClight.Context)
    (lowered definitions : List (Clight.Ident × Clight.GlobDef)) : List Clight.Ident :=
  (definitionCallees lowered).filter fun callee =>
    (headerFunctionIdentifiers context).contains callee &&
      !(definitions.map Prod.fst).contains callee

/--
When `unresolvedHeaderCallees context lowered definitions` is empty, every direct callee of an
internal function of `lowered` that is one of `headerFunctionIdentifiers context` names a
definition of `definitions`.
-/
theorem exists_mem_of_unresolvedHeaderCallees_eq_nil {context : ToClight.Context}
    {lowered definitions : List (Clight.Ident × Clight.GlobDef)}
    (resolved : unresolvedHeaderCallees context lowered definitions = [])
    {identifier : Clight.Ident} {function : Clight.Function}
    (member : (identifier, .function (.internal function)) ∈ lowered)
    {callee : Clight.Ident} (calls : callee ∈ directCallees function.body)
    (headerCallee : callee ∈ headerFunctionIdentifiers context) :
    ∃ definition, (callee, definition) ∈ definitions := by
  cases contains : (definitions.map Prod.fst).contains callee with
  | true =>
      obtain ⟨⟨name, definition⟩, definitionMember, name_eq⟩ :=
        List.mem_map.mp (List.contains_iff_mem.mp contains)
      cases name_eq
      exact ⟨definition, definitionMember⟩
  | false =>
      have inCallees : callee ∈ definitionCallees lowered :=
        List.mem_flatMap.mpr ⟨_, member, calls⟩
      have inHeader : callee ∈ unresolvedHeaderCallees context lowered definitions :=
        List.mem_filter.mpr ⟨inCallees, by
          simp only [List.contains_iff_mem.mpr headerCallee, contains, Bool.not_false,
            Bool.and_self]⟩
      rw [resolved] at inHeader
      exact absurd inHeader List.not_mem_nil

/-! ## Repeated external declarations

The lowering of a unit with a `Nat` comparison declares the adapted `lean_is_scalar`
(`ToClight.natCompareBodies`), which the header of an inline-closure configuration declares too.
C allows repeated compatible declarations, and CompCert's linking merges equal external
declarations. `assemble` keeps one entry per identifier: it drops a lowered external declaration
when the header has an entry with its identifier and the same declaration, which
`externalDeclarationBEq` checks and `eq_of_externalDeclarationBEq` proves equal.
-/

/--
Equality of two Clight types as a Boolean, for the types of external function declarations:
`true` only of equal types, and `false` when either type is or contains an array or a function
type.
-/
def declarationTypeBEq : Clight.CType → Clight.CType → Bool
  | .void, type => match type with | .void => true | _ => false
  | .int size signedness attr, type => match type with
    | .int size' signedness' attr' => size == size' && signedness == signedness' && attr == attr'
    | _ => false
  | .long signedness attr, type => match type with
    | .long signedness' attr' => signedness == signedness' && attr == attr'
    | _ => false
  | .float size attr, type => match type with
    | .float size' attr' => size == size' && attr == attr'
    | _ => false
  | .pointer element attr, type => match type with
    | .pointer element' attr' => declarationTypeBEq element element' && attr == attr'
    | _ => false
  | .struct name attr, type => match type with
    | .struct name' attr' => name == name' && attr == attr'
    | _ => false
  | .union name attr, type => match type with
    | .union name' attr' => name == name' && attr == attr'
    | _ => false
  | .array .., _ | .function .., _ => false

/-- `declarationTypeBEq` holds only of equal types. -/
theorem eq_of_declarationTypeBEq : ∀ {type type' : Clight.CType},
    declarationTypeBEq type type' = true → type = type'
  | .void, type', h | .int .., type', h | .long .., type', h | .float .., type', h
  | .struct .., type', h | .union .., type', h => by
      cases type' <;> simp_all [declarationTypeBEq]
  | .pointer element attr, type', h => by
      cases type' with
      | pointer element' attr' =>
          simp only [declarationTypeBEq, Bool.and_eq_true, beq_iff_eq] at h
          rw [eq_of_declarationTypeBEq h.1, h.2]
      | _ => simp [declarationTypeBEq] at h
  | .array .., _, h | .function .., _, h => by simp [declarationTypeBEq] at h

/-- Equality of two lists of Clight types by `declarationTypeBEq`, as a Boolean. -/
def declarationTypesBEq : List Clight.CType → List Clight.CType → Bool
  | [], [] => true
  | type :: types, type' :: types' =>
      declarationTypeBEq type type' && declarationTypesBEq types types'
  | _, _ => false

/-- `declarationTypesBEq` holds only of equal lists. -/
theorem eq_of_declarationTypesBEq : ∀ {types types' : List Clight.CType},
    declarationTypesBEq types types' = true → types = types'
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [declarationTypesBEq, Bool.and_eq_true] at h
      rw [eq_of_declarationTypeBEq h.1, eq_of_declarationTypesBEq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [declarationTypesBEq] at h

/-- Two external types with the same constructor index are equal. -/
theorem ExternalType.eq_of_ctorIdx_eq : ∀ {type type' : Clight.ExternalType},
    type.ctorIdx = type'.ctorIdx → type = type' := by
  intro type type' h
  cases type <;> cases type' <;> first | rfl | exact absurd h (by decide)

/-- Equality of two lists of external types by constructor index, as a Boolean. -/
def externalTypesBEq : List Clight.ExternalType → List Clight.ExternalType → Bool
  | [], [] => true
  | type :: types, type' :: types' =>
      type.ctorIdx == type'.ctorIdx && externalTypesBEq types types'
  | _, _ => false

/-- `externalTypesBEq` holds only of equal lists. -/
theorem eq_of_externalTypesBEq : ∀ {types types' : List Clight.ExternalType},
    externalTypesBEq types types' = true → types = types'
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [externalTypesBEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [ExternalType.eq_of_ctorIdx_eq h.1, eq_of_externalTypesBEq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [externalTypesBEq] at h

section ByteComparisons

attribute [local instance high] Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/--
Equality of two global definitions that are external functions of CompCert's `EF_external`
kind, as a Boolean: `true` only of equal definitions, and `false` for every other definition.
The two function names are compared by their UTF-8 bytes (`Utf8.decEq`), no comparison of two strings.
-/
def externalDeclarationBEq : Clight.GlobDef → Clight.GlobDef → Bool
  | .function (.external (.external name signature) arguments result convention),
      .function (.external (.external name' signature') arguments' result' convention') =>
      name == name' && externalTypesBEq signature.arguments signature'.arguments &&
        signature.result.ctorIdx == signature'.result.ctorIdx &&
        signature.callingConvention == signature'.callingConvention &&
        declarationTypesBEq arguments arguments' && declarationTypeBEq result result' &&
        convention == convention'
  | _, _ => false

end ByteComparisons

/-- `externalDeclarationBEq` holds only of equal definitions. -/
theorem eq_of_externalDeclarationBEq {definition definition' : Clight.GlobDef}
    (h : externalDeclarationBEq definition definition' = true) : definition = definition' := by
  unfold externalDeclarationBEq at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨name_eq, arguments_eq⟩, result_eq⟩, convention_eq⟩, types_eq⟩, type_eq⟩,
      convention'_eq⟩ := h
    rename_i signature _ _ _ _ signature' _ _ _
    have signature_eq : signature = signature' := by
      cases signature
      cases signature'
      simp only at arguments_eq result_eq convention_eq
      rw [eq_of_externalTypesBEq arguments_eq, ExternalType.eq_of_ctorIdx_eq result_eq,
        convention_eq]
    rw [name_eq, signature_eq, eq_of_declarationTypesBEq types_eq, eq_of_declarationTypeBEq type_eq,
      convention'_eq]
  · cases h

/--
Whether `header` repeats the definition `entry`: `entry` is an external function declaration
(`externalDeclarationBEq`) and `header` has an entry with its identifier and an equal
declaration. C allows a function to be declared more than once, and CompCert's linking merges
two equal external declarations (`Linking.link_fundef`).
-/
def repeatsDeclaration (header : List (Clight.Ident × Clight.GlobDef))
    (entry : Clight.Ident × Clight.GlobDef) : Bool :=
  match entry.2 with
  | .function (.external ..) =>
      header.any fun headerEntry =>
        headerEntry.1 == entry.1 && externalDeclarationBEq headerEntry.2 entry.2
  | _ => false

/-- A definition that `header` repeats is an entry of `header`. -/
theorem mem_of_repeatsDeclaration {header : List (Clight.Ident × Clight.GlobDef)}
    {entry : Clight.Ident × Clight.GlobDef} (repeats : repeatsDeclaration header entry = true) :
    entry ∈ header := by
  unfold repeatsDeclaration at repeats
  split at repeats
  · obtain ⟨headerEntry, member, same⟩ := List.any_eq_true.mp repeats
    simp only [Bool.and_eq_true, beq_iff_eq] at same
    have entry_eq : headerEntry = entry :=
      Prod.ext same.1 (eq_of_externalDeclarationBEq same.2)
    exact entry_eq ▸ member
  · cases repeats

/--
The lowered definitions `lowered` without those that the header definitions `header` repeat
(`repeatsDeclaration`): the definitions that the lowered unit adds to the program.
-/
def withoutRepeatedDeclarations (header lowered : List (Clight.Ident × Clight.GlobDef)) :
    List (Clight.Ident × Clight.GlobDef) :=
  lowered.filter fun entry => !repeatsDeclaration header entry

/-- Every lowered definition is an entry of `header` or of `withoutRepeatedDeclarations`. -/
theorem mem_or_mem_withoutRepeatedDeclarations
    {header lowered : List (Clight.Ident × Clight.GlobDef)}
    {entry : Clight.Ident × Clight.GlobDef} (member : entry ∈ lowered) :
    entry ∈ header ∨ entry ∈ withoutRepeatedDeclarations header lowered := by
  cases repeats : repeatsDeclaration header entry with
  | true => exact .inl (mem_of_repeatsDeclaration repeats)
  | false =>
      exact .inr (List.mem_filter.mpr ⟨member, by simp [repeats]⟩)

/-- `withoutRepeatedDeclarations` keeps a sublist of the lowered definitions. -/
theorem withoutRepeatedDeclarations_sublist
    (header lowered : List (Clight.Ident × Clight.GlobDef)) :
    (withoutRepeatedDeclarations header lowered).Sublist lowered :=
  List.filter_sublist

/-- Dropping the header's repeated declarations twice drops them once. -/
theorem withoutRepeatedDeclarations_idem (header lowered : List (Clight.Ident × Clight.GlobDef)) :
    withoutRepeatedDeclarations header (withoutRepeatedDeclarations header lowered) =
      withoutRepeatedDeclarations header lowered := by
  simp only [withoutRepeatedDeclarations, List.filter_filter, Bool.and_self]

/-- Every name of `before ++ header ++ lowered` is a name of
`before ++ header ++ withoutRepeatedDeclarations header lowered`. -/
theorem mem_names_withoutRepeatedDeclarations
    {before header lowered : List (Clight.Ident × Clight.GlobDef)} {name : Clight.Ident}
    (member : name ∈ (before ++ header ++ lowered).map Prod.fst) :
    name ∈ (before ++ header ++ withoutRepeatedDeclarations header lowered).map Prod.fst := by
  obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp member
  refine List.mem_map_of_mem ?_
  rcases List.mem_append.mp entryMember with beforeMember | loweredMember
  · exact List.mem_append_left _ beforeMember
  · rcases mem_or_mem_withoutRepeatedDeclarations loweredMember with headerMember | keptMember
    · exact List.mem_append_left _ (List.mem_append_right _ headerMember)
    · exact List.mem_append_right _ keptMember

/--
No call that `unresolvedHeaderCallees` scans is unresolved in
`before ++ header ++ withoutRepeatedDeclarations header lowered` when none is in
`before ++ header ++ lowered`.
-/
theorem unresolvedHeaderCallees_withoutRepeatedDeclarations {context : ToClight.Context}
    {scanned before header lowered : List (Clight.Ident × Clight.GlobDef)}
    (resolved : unresolvedHeaderCallees context scanned (before ++ header ++ lowered) = []) :
    unresolvedHeaderCallees context scanned
      (before ++ header ++ withoutRepeatedDeclarations header lowered) = [] := by
  unfold unresolvedHeaderCallees at resolved ⊢
  rw [List.filter_eq_nil_iff] at resolved ⊢
  intro callee calleeMember kept
  apply resolved callee calleeMember
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at kept ⊢
  refine ⟨kept.1, ?_⟩
  cases found : ((before ++ header ++ lowered).map Prod.fst).contains callee with
  | false => rfl
  | true =>
      have keptFound := List.contains_iff_mem.mpr
        (mem_names_withoutRepeatedDeclarations (List.contains_iff_mem.mp found))
      rw [kept.2] at keptFound
      cases keptFound

/-! ## Header declarations that the lowered unit defines

Scope: units whose lowered definitions define a function that the header declares external. No
unit of the current routes does: each assembles against the whole header, where such a unit
fails with `duplicateGlobalIdentifier`, and `assemble` itself is unchanged. `lean.h` defines some
runtime functions `static inline` that a header may declare external (the LP64 header declares
`lean_dec`), and a unit that needs the body of one defines it internally.
`HeaderBoundary.withoutDefined` removes from a header each external declaration that a lowered
internal function definition with the same identifier defines at the same Clight type: the same
parameter types, return type and calling convention (`definesDeclaration`,
`exists_of_definesDeclaration`). Assembled against that header, the internal definition replaces
the declaration. At any other type the declaration stays, and an internal header definition
always stays, so `assemble` still fails with `duplicateGlobalIdentifier` on such a clash.
Every other header definition stays (`HeaderBoundary.mem_withoutDefined`).
-/

/--
Whether the lowered definitions `lowered` define the header entry `entry`: `entry` is an external
function declaration and `lowered` has an internal function definition with its identifier, its
parameter types, its return type and its calling convention. `false` for every other entry.
-/
def definesDeclaration (lowered : List (Clight.Ident × Clight.GlobDef))
    (entry : Clight.Ident × Clight.GlobDef) : Bool :=
  match entry.2 with
  | .function (.external _ arguments result convention) =>
      lowered.any fun definition =>
        definition.1 == entry.1 &&
          match definition.2 with
          | .function (.internal function) =>
              declarationTypesBEq (function.parameters.map Prod.snd) arguments &&
                declarationTypeBEq function.returnType result &&
                function.callingConvention == convention
          | _ => false
  | _ => false

/--
A header entry that the lowered definitions define is an external declaration, and the lowered
definitions have an internal function with its identifier and its Clight type.
-/
theorem exists_of_definesDeclaration {lowered : List (Clight.Ident × Clight.GlobDef)}
    {entry : Clight.Ident × Clight.GlobDef} (defines : definesDeclaration lowered entry = true) :
    ∃ external arguments result convention function,
      entry.2 = .function (.external external arguments result convention) ∧
        (entry.1, .function (.internal function)) ∈ lowered ∧
        function.parameters.map Prod.snd = arguments ∧ function.returnType = result ∧
        function.callingConvention = convention := by
  obtain ⟨name, definition⟩ := entry
  cases definition with
  | «variable» _ => simp [definesDeclaration] at defines
  | function fundef =>
      cases fundef with
      | internal _ => simp [definesDeclaration] at defines
      | external external arguments result convention =>
          dsimp only [definesDeclaration] at defines
          obtain ⟨⟨name', definition'⟩, member, same⟩ := List.any_eq_true.mp defines
          cases definition' with
          | «variable» _ => simp at same
          | function fundef' =>
              cases fundef' with
              | external _ _ _ _ => simp at same
              | internal function =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at same
                  obtain ⟨name_eq, ⟨types, type⟩, convention_eq⟩ := same
                  subst name_eq
                  exact ⟨external, arguments, result, convention, function, rfl, member,
                    eq_of_declarationTypesBEq types, eq_of_declarationTypeBEq type, convention_eq⟩

/--
The header `header` without the external declarations that the lowered definitions `lowered`
define (`definesDeclaration`), and without their identifiers among its public names, so the
lowered unit's own public names decide whether such a definition is public.
-/
def HeaderBoundary.withoutDefined (header : HeaderBoundary)
    (lowered : List (Clight.Ident × Clight.GlobDef)) : HeaderBoundary where
  compositeTypes := header.compositeTypes
  definitions := header.definitions.filter fun entry => !definesDeclaration lowered entry
  publicInDefinitionOrder := header.publicInDefinitionOrder.filter fun name =>
    !header.definitions.any fun entry => entry.1 == name && definesDeclaration lowered entry

/-- Every header definition that the lowered definitions do not define stays in the header. -/
theorem HeaderBoundary.mem_withoutDefined {header : HeaderBoundary}
    {lowered : List (Clight.Ident × Clight.GlobDef)} {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ header.definitions)
    (kept : definesDeclaration lowered definition = false) :
    definition ∈ (header.withoutDefined lowered).definitions := by
  simp only [HeaderBoundary.withoutDefined, List.mem_filter, kept, Bool.not_false, and_true]
  exact member

/--
Assemble the CompCert program input: the helper declarations, the string globals in `strings`
order, the header definitions and the lowered definitions without the external declarations that
the header repeats (`withoutRepeatedDeclarations`). Assembly fails unless the definition
names are duplicate-free and every direct call of a lowered internal function that names one of
`headerFunctionIdentifiers context` (the functions whose prototypes
`ToClight.lowerTranslationUnit` drops) names a definition of the program
(`unresolvedHeaderCallees` is empty), so a header that does not define such a function is
rejected for a unit that calls it.
-/
def assemble (context : ToClight.Context)
    (header : HeaderBoundary)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident) :
    Result Clight.ProgramInput := do
  let helpers ← helperDefinitions context
  let sectionPublicInDefinitionOrder :=
    lowered.publicNames.reverse
  let definitions :=
    helpers ++ strings.ordered ++
      header.definitions ++ withoutRepeatedDeclarations header.definitions lowered.definitions
  if _definitionsChecked :
      (definitions.map Prod.fst).Nodup ∧
        unresolvedHeaderCallees context lowered.definitions definitions = [] then
    pure {
      compositeTypes := header.compositeTypes
      definitions := definitions
      publicNames :=
        (helpers.map Prod.fst ++
          header.publicInDefinitionOrder ++
          sectionPublicInDefinitionOrder).reverse
      main := main
    }
  else
    throw (match unresolvedHeaderCallees context lowered.definitions definitions with
      | [] => .duplicateGlobalIdentifier
      | callees => .unresolvedCall callees)

/--
A successfully assembled program is the record that `assemble` builds from the helpers
returned by `helperDefinitions`, and its definitions pass the two checks of `assemble`: duplicate-free
names and no unresolved header callee.
-/
private theorem assemble_program_eq
    {context : ToClight.Context}
    {header : HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit}
    {strings : StringGlobalOrder lowered.stringGlobals}
    {main : Clight.Ident}
    {program : Clight.ProgramInput}
    (assembled :
      assemble context header lowered strings main = .ok program) :
    ∃ helpers : List (Clight.Ident × Clight.GlobDef),
      program =
        { compositeTypes := header.compositeTypes
          definitions :=
            helpers ++ strings.ordered ++ header.definitions ++
              withoutRepeatedDeclarations header.definitions lowered.definitions
          publicNames :=
            (helpers.map Prod.fst ++ header.publicInDefinitionOrder ++
              lowered.publicNames.reverse).reverse
          main := main } ∧
        (program.definitions.map Prod.fst).Nodup ∧
        unresolvedHeaderCallees context lowered.definitions program.definitions = [] ∧
        helperDefinitions context = .ok helpers := by
  unfold assemble at assembled
  cases helpersResult : helperDefinitions context with
  | error error =>
      simp only [helpersResult, Bind.bind, Except.bind] at assembled
      cases assembled
  | ok helpers =>
      simp only [helpersResult, Bind.bind, Except.bind, Pure.pure,
        Except.pure] at assembled
      split at assembled
      · next checked =>
        cases assembled
        exact ⟨helpers, rfl, checked.1, checked.2, rfl⟩
      · cases assembled

/--
Every successfully assembled CompCert program has duplicate-free global
definition names, as required by `AST.prog_defmap_norepet`.
-/
theorem assemble_definitionNamesNodup
    (context : ToClight.Context)
    (header : HeaderBoundary)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    (assembled :
      assemble context header lowered strings main = .ok program) :
    (program.definitions.map Prod.fst).Nodup := by
  obtain ⟨-, -, nodup, -⟩ := assemble_program_eq assembled
  exact nodup

/--
Successful assembly stores the supplied entry atom unchanged in
`prog_main`.
-/
theorem assemble_main_eq
    (context : ToClight.Context)
    (header : HeaderBoundary)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    (assembled :
      assemble context header lowered strings main = .ok program) :
    program.main = main := by
  obtain ⟨helpers, rfl, -⟩ := assemble_program_eq assembled
  rfl

/-- The public symbols of the lowered unit remain public after the prelude is prepended. -/
theorem assemble_loweredPublicName_mem {context : ToClight.Context} {header : HeaderBoundary}
    {lowered : ToClight.LoweredTranslationUnit} {strings : StringGlobalOrder lowered.stringGlobals}
    {main identifier : Clight.Ident} {program : Clight.ProgramInput}
    (member : identifier ∈ lowered.publicNames)
    (assembled : assemble context header lowered strings main = .ok program) :
    identifier ∈ program.publicNames := by
  obtain ⟨helpers, rfl, -⟩ := assemble_program_eq assembled
  exact List.mem_reverse.mpr (List.mem_append_right _ (List.mem_reverse.mpr member))

/--
Successful assembly stores the reconstructed preprocessed-header composite
definitions unchanged.
-/
theorem assemble_compositeTypes_eq
    (context : ToClight.Context)
    (header : HeaderBoundary)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    (assembled :
      assemble context header lowered strings main = .ok program) :
    program.compositeTypes = header.compositeTypes := by
  obtain ⟨helpers, rfl, -⟩ := assemble_program_eq assembled
  rfl

/--
Successful CompCert program assembly preserves every definition produced by
the checked generated-C lowering: an external declaration that the header repeats is the header's
entry.
-/
theorem assemble_loweredDefinition_mem
    (context : ToClight.Context)
    (header : HeaderBoundary)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ lowered.definitions)
    (assembled :
      assemble context header lowered strings main = .ok program) :
    definition ∈ program.definitions := by
  obtain ⟨helpers, rfl, -⟩ := assemble_program_eq assembled
  rcases mem_or_mem_withoutRepeatedDeclarations (header := header.definitions) member with
    headerMember | keptMember
  · simp [headerMember]
  · simp [keptMember]

/--
Successful CompCert program assembly preserves every definition supplied by
the independently reconstructed preprocessed-header boundary.
-/
theorem assemble_headerDefinition_mem
    (context : ToClight.Context)
    (header : HeaderBoundary)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    {definition : Clight.Ident × Clight.GlobDef}
    (member : definition ∈ header.definitions)
    (assembled :
      assemble context header lowered strings main = .ok program) :
    definition ∈ program.definitions := by
  obtain ⟨helpers, rfl, -⟩ := assemble_program_eq assembled
  simp [member]

/--
Every direct call of a lowered internal function of a successfully assembled program that names
one of `headerFunctionIdentifiers context` names a definition of the program: a unit that calls
`lean_usize_to_nat` through the prototype the lowering drops assembles only with a header that
defines it.
-/
theorem assemble_exists_callee_mem
    (context : ToClight.Context)
    (header : HeaderBoundary)
    (lowered : ToClight.LoweredTranslationUnit)
    (strings : StringGlobalOrder lowered.stringGlobals)
    (main : Clight.Ident)
    (program : Clight.ProgramInput)
    (assembled :
      assemble context header lowered strings main = .ok program)
    {identifier : Clight.Ident} {function : Clight.Function}
    (member : (identifier, .function (.internal function)) ∈ lowered.definitions)
    {callee : Clight.Ident} (calls : callee ∈ directCallees function.body)
    (headerCallee : callee ∈ headerFunctionIdentifiers context) :
    ∃ definition, (callee, definition) ∈ program.definitions := by
  obtain ⟨-, -, -, resolved, -⟩ := assemble_program_eq assembled
  exact exists_mem_of_unresolvedHeaderCallees_eq_nil resolved member calls headerCallee

end CertiLean.EmitC.Program

namespace CertiLean.CompCert.V318.FrontendHelpers

open Clight
open CertiLean.EmitC.ScalarClight
  (signedIntType signedLongType uint32Type uint64Type float32Type float64Type)

/-- A runtime helper of `runtimeHelpers`: its name, external signature, Clight argument types, and Clight result
type. -/
structure RuntimeHelper where
  name : String
  signature : Signature
  arguments : List CType
  result : CType

/-- The global definition of a helper: an external runtime function (`.runtime`) with its name and signature, its
Clight argument and result types, and the default calling convention. -/
def RuntimeHelper.toGlobDef (helper : RuntimeHelper) : GlobDef :=
  .function <| .external
    (.runtime helper.name helper.signature)
    helper.arguments
    helper.result
    defaultCallingConvention

private def signature
    (arguments : List ExternalType)
    (result : ExternalType) :
    Signature where
  arguments := arguments
  result := result

private def helper
    (name : String)
    (signatureArguments : List ExternalType)
    (signatureResult : ExternalType)
    (arguments : List CType)
    (result : CType) :
    RuntimeHelper where
  name := name
  signature := signature signatureArguments signatureResult
  arguments := arguments
  result := result

/--
The exact helper list prepended by CompCert 3.18's C frontend on the pinned
x86_64-linux target.
-/
@[no_expose] def runtimeHelpers : List RuntimeHelper := [
  helper "__compcert_va_int32"
    [.pointer] .int [(.pointer .void noAttr)] uint32Type,
  helper "__compcert_va_int64"
    [.pointer] .long [(.pointer .void noAttr)] uint64Type,
  helper "__compcert_va_float64"
    [.pointer] .float [(.pointer .void noAttr)] float64Type,
  helper "__compcert_va_composite"
    [.pointer, .long] .pointer [(.pointer .void noAttr), uint64Type] (.pointer .void noAttr),
  helper "__compcert_i64_dtos"
    [.float] .long [float64Type] signedLongType,
  helper "__compcert_i64_dtou"
    [.float] .long [float64Type] uint64Type,
  helper "__compcert_i64_stod"
    [.long] .float [signedLongType] float64Type,
  helper "__compcert_i64_utod"
    [.long] .float [uint64Type] float64Type,
  helper "__compcert_i64_stof"
    [.long] .single [signedLongType] float32Type,
  helper "__compcert_i64_utof"
    [.long] .single [uint64Type] float32Type,
  helper "__compcert_i64_sdiv"
    [.long, .long] .long [signedLongType, signedLongType] signedLongType,
  helper "__compcert_i64_udiv"
    [.long, .long] .long [uint64Type, uint64Type] uint64Type,
  helper "__compcert_i64_smod"
    [.long, .long] .long [signedLongType, signedLongType] signedLongType,
  helper "__compcert_i64_umod"
    [.long, .long] .long [uint64Type, uint64Type] uint64Type,
  helper "__compcert_i64_shl"
    [.long, .int] .long [signedLongType, signedIntType] signedLongType,
  helper "__compcert_i64_shr"
    [.long, .int] .long [uint64Type, signedIntType] uint64Type,
  helper "__compcert_i64_sar"
    [.long, .int] .long [signedLongType, signedIntType] signedLongType,
  helper "__compcert_i64_smulh"
    [.long, .long] .long [signedLongType, signedLongType] signedLongType,
  helper "__compcert_i64_umulh"
    [.long, .long] .long [uint64Type, uint64Type] uint64Type
]

private def bindHelpers :
    List RuntimeHelper → Positive → List (Ident × GlobDef)
  | [], _ => []
  | helper :: tail, identifier =>
      (identifier, helper.toGlobDef) ::
        bindHelpers tail (positiveSucc identifier)

private def helperIdentifiers :
    List RuntimeHelper → Positive → List Ident
  | [], _ => []
  | _ :: tail, identifier =>
      identifier :: helperIdentifiers tail (positiveSucc identifier)

/-- Assign consecutive positive identifiers to the pinned helper list. -/
@[no_expose] def definitions (first : Positive) : List (Ident × GlobDef) :=
  bindHelpers runtimeHelpers first

/-- The identifiers assigned by `definitions`, in the same order. -/
@[no_expose] def identifiers (first : Positive) : List Ident :=
  helperIdentifiers runtimeHelpers first

end CertiLean.CompCert.V318.FrontendHelpers
