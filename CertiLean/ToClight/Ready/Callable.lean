/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.KeyTrie.Members
public import CertiLean.EmitC.ModuleInitializer
public import CertiLean.EmitC.Resolve
public import CertiLean.Impure.Fuel
public import CertiLean.ToClight.Function

/-!
# Callable readiness for generated partial applications

The C emitter stores `info.cName` in every partial-application
closure, using `info.resultType` and `info.argumentTypes` as the function
expression type. This module checks the exact emitted Surface-C translation
unit and retains a matching callable occurrence for every `.pap` in every
internalized body.

An internal definition is usable unless it initializes the module
(`Surface.FunctionDefinition.InitializesModule`), which no partial application does: another file of
the same module may define this function differently. A declaration is usable only when
its name is not in `ToClight.definedFunctionNames` of the complete unit (no
definition of the unit and no function of `ToClight.headerFunctionNames` has
that name), matching the declaration-shadowing rule of checked Clight lowering.
-/

@[expose] public section

namespace CertiLean.EmitC.PartialApplicationCallableReadiness

open Lean
open Lean.Compiler.LCNF

/--
One exact Surface-C function occurrence whose name and full source function
type agree with the expression emitted into a partial-application closure. A
declaration must be a prototype (`Surface.FunctionDeclaration.prototyped`): the
closure's function expression has the prototyped type, and an unprototyped
declaration has the unprototyped calling convention.
-/
inductive SurfaceOccurrence
    (definitionNames : List String)
    (info : Direct.FunctionInfo) :
    List Surface.ExternalItem → Type where
  | internal
      {items : List Surface.ExternalItem}
      (definition : Surface.FunctionDefinition)
      (member :
        .functionDefinition definition ∈ items)
      (name_eq :
        definition.name = info.cName)
      (resultEmission :
        info.resultType = .ok definition.result)
      (argumentEmission :
        info.argumentTypes =
          .ok (definition.parameters.map (fun parameter =>
            parameter.type)))
      (ordinary : ¬ definition.InitializesModule) :
      SurfaceOccurrence definitionNames info items
  | external
      {items : List Surface.ExternalItem}
      (declaration : Surface.FunctionDeclaration)
      (member :
        .functionDeclaration declaration ∈ items)
      (notDefined :
        definitionNames.contains declaration.name = false)
      (name_eq :
        declaration.name = info.cName)
      (resultEmission :
        info.resultType = .ok declaration.result)
      (argumentEmission :
        info.argumentTypes =
          .ok (declaration.parameters.map (fun parameter =>
            parameter.type)))
      (prototyped : declaration.prototyped = true) :
      SurfaceOccurrence definitionNames info items

/--
The reasons the callable-readiness check fails: it runs out of fuel (`outOfFuel`),
`Direct.requireFunction` finds no function for the name `functionName` (`missingFunction`), or the
emitted unit has no matching callable Surface-C occurrence of the function `functionName`
(`missingCallableOccurrence`).
-/
inductive CheckError where
  | outOfFuel
  | missingFunction (functionName : Name)
  | missingCallableOccurrence (functionName : Name)
  deriving Repr

/-- `List.contains` at the boolean equality of strings that `Utf8.decEq` gives is `List.contains` at the default one
(`Utf8.beq_eq`). A theorem of its own, so that the value of the check below names this theorem and not the default
instance (`instDecidableEqString`) of the occurrence's `notDefined`. -/
private theorem contains_eq_false_of_bytes
    {names : List String}
    {name : String}
    (notDefined :
      @List.contains String (@instBEqOfDecidableEq String Utf8.decEq) names name = false) :
    names.contains name = false := by
  rw [Utf8.beq_eq] at notDefined
  exact notDefined

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The name comparisons of this check (`definition.name = info.cName`, `definitionNames.contains declaration.name`)
decide the C names by their UTF-8 bytes (`Utf8.decEq`, which is `instDecidableEqString` by `Utf8.decEq_eq`;
`contains_eq_false_of_bytes` gives the occurrence's `notDefined` at the default `BEq String`), so that a kernel
evaluation of an entry check does not decide `String.decEq`. The search keeps the complete item list `allItems` and
the proof `sub` that the items left to search are among them, and builds the occurrence of `allItems` at the item it
finds: no occurrence of a tail is lifted (an eliminator of `SurfaceOccurrence` has the default `BEq String` in the
type of its `notDefined` field). -/
private def checkSurfaceOccurrenceIn
    (definitionNames : List String)
    (info : Direct.FunctionInfo)
    {result : Surface.CType}
    {arguments : List Surface.CType}
    (resultEmission :
      info.resultType = .ok result)
    (argumentEmission :
      info.argumentTypes = .ok arguments)
    (allItems : List Surface.ExternalItem) :
    (items : List Surface.ExternalItem) →
      (∀ item, item ∈ items → item ∈ allItems) →
      Option (SurfaceOccurrence definitionNames info allItems)
  | [], _ =>
      none
  | .functionDefinition definition :: items, sub =>
      if name_eq : definition.name = info.cName then
        if result_eq : definition.result = result then
          if arguments_eq :
              definition.parameters.map
                  (fun parameter => parameter.type) =
                arguments then
            if ordinary : definition.InitializesModule then
              (checkSurfaceOccurrenceIn definitionNames info
                resultEmission argumentEmission allItems items
                (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
            else
              some (.internal definition (sub _ (by simp)) name_eq
                (by simpa [result_eq] using resultEmission)
                (by simpa [arguments_eq] using argumentEmission) ordinary)
          else
            (checkSurfaceOccurrenceIn definitionNames info
              resultEmission argumentEmission allItems items
              (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
        else
          (checkSurfaceOccurrenceIn definitionNames info
            resultEmission argumentEmission allItems items
            (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
      else
        (checkSurfaceOccurrenceIn definitionNames info
          resultEmission argumentEmission allItems items
          (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
  | .functionDeclaration declaration :: items, sub =>
      -- Only a matching prototype needs a scan for a shadowing definition.
      if name_eq : declaration.name = info.cName then
        if notDefined : definitionNames.contains declaration.name = false then
          if result_eq : declaration.result = result then
            if arguments_eq :
                declaration.parameters.map
                    (fun parameter => parameter.type) =
                  arguments then
              if prototyped : declaration.prototyped = true then
                some (.external declaration (sub _ (by simp))
                  (contains_eq_false_of_bytes notDefined) name_eq
                  (by simpa [result_eq] using resultEmission)
                  (by simpa [arguments_eq] using argumentEmission)
                  prototyped)
              else
                (checkSurfaceOccurrenceIn definitionNames info
                  resultEmission argumentEmission allItems items
                  (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
            else
              (checkSurfaceOccurrenceIn definitionNames info
                resultEmission argumentEmission allItems items
                (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
          else
            (checkSurfaceOccurrenceIn definitionNames info
              resultEmission argumentEmission allItems items
              (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
        else
          (checkSurfaceOccurrenceIn definitionNames info
            resultEmission argumentEmission allItems items
            (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
      else
        (checkSurfaceOccurrenceIn definitionNames info
          resultEmission argumentEmission allItems items
          (fun item' member => sub item' (List.mem_cons_of_mem _ member)))
  | .include _ :: items, sub
  | .conditional _ _ _ :: items, sub
  | .pragma _ :: items, sub
  | .globalDefinition _ :: items, sub =>
      (checkSurfaceOccurrenceIn definitionNames info
        resultEmission argumentEmission allItems items
        (fun item' member => sub item' (List.mem_cons_of_mem _ member)))

end ByteComparisons

/-- The bucket key only prunes impossible candidates. All surviving names,
types and shadowing still pass through the complete occurrence check. -/
private def symbolKey (s : String) : Nat :=
  s.utf8ByteSize

/-- A callable item has the key of its C name. -/
private def itemKey : Surface.ExternalItem → Nat
  | .functionDefinition f => symbolKey f.name
  | .functionDeclaration f => symbolKey f.name
  | _ => 0

/-- Supply a table of candidate lists made from the actual items. -/
private def candidates (items : List Surface.ExternalItem) :
    Nat → { xs : List Surface.ExternalItem // xs ⊆ items } :=
  let byName := KeyTrie.grouped itemKey id items
  fun key => ⟨byName key, by
    unfold byName
    rw [KeyTrie.grouped_eq]
    exact fun _ h => (List.mem_filter.mp h).1⟩

/-- The entire unit determines whether a declaration is shadowed. -/
private abbrev Definitions (unit : Surface.TranslationUnit) :=
  Thunk ({ names : List String // names = ToClight.definedFunctionNames unit.items } ×
    (Nat → { xs : List Surface.ExternalItem // xs ⊆ unit.items }))

/-- Share the definitions and candidate table at every closure site. -/
private def definitions (unit : Surface.TranslationUnit) : Definitions unit :=
  Thunk.mk fun _ => (⟨ToClight.definedFunctionNames unit.items, rfl⟩, candidates unit.items)

/-- Search the actual items using this unit's complete definition list. -/
private def occurrence
    (info : Direct.FunctionInfo)
    (unit : Surface.TranslationUnit) (names : Definitions unit) :
    Option (SurfaceOccurrence (ToClight.definedFunctionNames unit.items) info unit.items) :=
  match resultEmission : info.resultType with
  | .error _ => none
  | .ok _ =>
    match argumentEmission : info.argumentTypes with
    | .error _ => none
    | .ok _ =>
      let found := names.get.2 (symbolKey info.cName)
      names.get.1.property ▸ checkSurfaceOccurrenceIn
        names.get.1.val info resultEmission argumentEmission unit.items found.val
        (fun _ member => found.property member)

/-- Check one function table entry against the exact emitted unit. -/
@[no_expose] def checkSurfaceOccurrence (info : Direct.FunctionInfo) (unit : Surface.TranslationUnit) :
    Option (SurfaceOccurrence (ToClight.definedFunctionNames unit.items) info unit.items) :=
  occurrence info unit (definitions unit)

/-- The resolved function entry and callable Surface-C occurrence for one site. -/
structure CallableEntry
    (context : Direct.Context)
    (unit : Surface.TranslationUnit)
    (functionName : Name) : Type where
  info : Direct.FunctionInfo
  requireFunctionEmission :
    Direct.requireFunction context functionName = .ok info
  occurrence :
    SurfaceOccurrence
      (ToClight.definedFunctionNames unit.items)
      info unit.items

private def checkCallableEntry
    (context : Direct.Context)
    (unit : Surface.TranslationUnit) (names : Definitions unit)
    (functionName : Name) :
    Except CheckError (CallableEntry context unit functionName) :=
  match requireFunctionEmission :
      Direct.requireFunction context functionName with
  | .error _ =>
      .error (.missingFunction functionName)
  | .ok info =>
      match occurrence info unit names with
      | none =>
          .error (.missingCallableOccurrence functionName)
      | some occurrence =>
          .ok {
            info
            requireFunctionEmission
            occurrence
          }

/-- Only partial applications impose a callable-occurrence obligation. -/
def LetValueReady
    (context : Direct.Context)
    (unit : Surface.TranslationUnit) :
    LetValue .impure → Type
  | .pap functionName _ =>
      CallableEntry context unit functionName
  | _ =>
      Unit

private def checkLetValue
    (context : Direct.Context)
    (unit : Surface.TranslationUnit) (names : Definitions unit) :
    (value : LetValue .impure) →
      Except CheckError (LetValueReady context unit value)
  | .pap functionName _ =>
      checkCallableEntry context unit names functionName
  | .lit _ | .erased | .fvar _ _ | .ctor _ _
  | .oproj _ _ | .uproj _ _ | .sproj _ _ _
  | .fap _ _ | .reset _ _ | .reuse _ _ _ _
  | .box _ _ | .unbox _ | .isShared _ =>
      .ok ()

mutual

  /-- Callable readiness through every constructor of impure LCNF code. -/
  inductive CodeReady
      (context : Direct.Context)
      (unit : Surface.TranslationUnit) :
      Code .impure → Type where
    | letDecl
        (valueReady :
          LetValueReady context unit declaration.value)
        (nextReady : CodeReady context unit next) :
        CodeReady context unit (.let declaration next)
    | joinPoint
        (bodyReady : CodeReady context unit declaration.value)
        (nextReady : CodeReady context unit next) :
        CodeReady context unit (.jp declaration next)
    | jump :
        CodeReady context unit (.jmp fvarId arguments)
    | cases
        (alternatives :
          AltsReady context unit cases.alts.toList) :
        CodeReady context unit (.cases cases)
    | return :
        CodeReady context unit (.return fvarId)
    | unreachable :
        CodeReady context unit (.unreach type)
    | objectSet
        (nextReady : CodeReady context unit next) :
        CodeReady context unit (.oset objectId index value next)
    | usizeSet
        (nextReady : CodeReady context unit next) :
        CodeReady context unit (.uset objectId index valueId next)
    | scalarSet
        (nextReady : CodeReady context unit next) :
        CodeReady context unit
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (nextReady : CodeReady context unit next) :
        CodeReady context unit (.setTag objectId tag next)
    | increment
        (nextReady : CodeReady context unit next) :
        CodeReady context unit
          (.inc objectId count check persistent next)
    | decrement
        (nextReady : CodeReady context unit next) :
        CodeReady context unit
          (.dec objectId count check persistent objects next)
    | delete
        (nextReady : CodeReady context unit next) :
        CodeReady context unit (.del objectId next)

  /-- Callable readiness for one real impure LCNF case alternative. -/
  inductive AltReady
      (context : Direct.Context)
      (unit : Surface.TranslationUnit) :
      Alt .impure → Type where
    | constructor
        (codeReady : CodeReady context unit code) :
        AltReady context unit (.ctorAlt info code)
    | default
        (codeReady : CodeReady context unit code) :
        AltReady context unit (.default code)

  /-- Data-retaining readiness for an exact alternative list. -/
  inductive AltsReady
      (context : Direct.Context)
      (unit : Surface.TranslationUnit) :
      List (Alt .impure) → Type where
    | nil :
        AltsReady context unit []
    | cons
        (headReady : AltReady context unit alternative)
        (tailReady : AltsReady context unit alternatives) :
        AltsReady context unit (alternative :: alternatives)

end

private def checkAltWithFuel
    (_fuel : Nat)
    (context : Direct.Context)
    (unit : Surface.TranslationUnit)
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (CodeReady context unit code)) :
    Except CheckError (AltReady context unit alternative) :=
  match halternative : alternative with
  | .ctorAlt _ code => do
      let ready ← checkCode code
      return halternative.symm ▸ .constructor ready
  | .default code => do
      let ready ← checkCode code
      return halternative.symm ▸ .default ready

private def checkAltsWithFuel
    (fuel : Nat)
    (context : Direct.Context)
    (unit : Surface.TranslationUnit)
    (checkCode :
      (code : Code .impure) →
        Except CheckError (CodeReady context unit code)) :
    (alternatives : List (Alt .impure)) →
      Except CheckError (AltsReady context unit alternatives)
  | [] =>
      .ok .nil
  | alternative :: alternatives => do
      let headReady ←
        checkAltWithFuel fuel context unit alternative checkCode
      let tailReady ←
        checkAltsWithFuel fuel context unit checkCode alternatives
      return .cons headReady tailReady

/-- Check all code constructors against one list of shadowing definitions. -/
private def checkCode (unit : Surface.TranslationUnit) (names : Definitions unit) :
    (fuel : Nat) →
    (context : Direct.Context) →
    (code : Code .impure) →
      Except CheckError (CodeReady context unit code)
  | 0, _, _ =>
      .error .outOfFuel
  | fuel + 1, context, code => do
      match hcode : code with
      | .let declaration next =>
          let valueReady ←
            checkLetValue context unit names declaration.value
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .letDecl valueReady nextReady
      | .jp declaration next =>
          let bodyReady ←
            checkCode unit names fuel context declaration.value
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .joinPoint bodyReady nextReady
      | .jmp _ _ =>
          return hcode.symm ▸ .jump
      | .cases cases =>
          let recurse := fun nested =>
            checkCode unit names fuel context nested
          let alternatives ←
            checkAltsWithFuel fuel context unit recurse
              cases.alts.toList
          return hcode.symm ▸ .cases alternatives
      | .return _ =>
          return hcode.symm ▸ .return
      | .unreach _ =>
          return hcode.symm ▸ .unreachable
      | .oset _ _ _ next =>
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .objectSet nextReady
      | .uset _ _ _ next =>
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .usizeSet nextReady
      | .sset _ _ _ _ _ next =>
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .scalarSet nextReady
      | .setTag _ _ next =>
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .setTag nextReady
      | .inc _ _ _ _ next =>
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .increment nextReady
      | .dec _ _ _ _ _ next =>
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .decrement nextReady
      | .del _ next =>
          let nextReady ←
            checkCode unit names fuel context next
          return hcode.symm ▸ .delete nextReady

/-- Total proof-producing traversal of every impure LCNF code constructor. -/
@[no_expose] def checkCodeWithFuel (fuel : Nat) (context : Direct.Context)
    (unit : Surface.TranslationUnit) (code : Code .impure) :
    Except CheckError (CodeReady context unit code) :=
  checkCode unit (definitions unit) fuel context code

/--
Callable readiness of an impure declaration value: `CodeReady context unit code` for a body
`.code code`, and `Unit` (no obligation) for an external declaration `.extern _`.
-/
def DeclValueReady
    (context : Direct.Context)
    (unit : Surface.TranslationUnit) :
    DeclValue .impure → Type
  | .code code =>
      CodeReady context unit code
  | .extern _ =>
      Unit

/-- Callable readiness for one exact internalized declaration. -/
structure DeclReady
    (baseContext : Direct.Context)
    (unit : Surface.TranslationUnit)
    (declaration : Decl .impure) : Type where
  value :
    DeclValueReady
      (FunctionContext.forDeclaration baseContext declaration)
      unit declaration.value

private def checkDecl
    (baseContext : Direct.Context)
    (unit : Surface.TranslationUnit) (names : Definitions unit)
    (declaration : Decl .impure) :
    Except CheckError (DeclReady baseContext unit declaration) :=
  let context :=
    FunctionContext.forDeclaration baseContext declaration
  match hvalue : declaration.value with
  | .extern _ =>
      .ok {
        value := by
          rw [hvalue]
          exact ()
      }
  | .code code => do
      let ready ←
        checkCode unit names (codeFuel code + 1) context code
      return {
        value := by
          simpa [DeclValueReady, hvalue] using ready
      }

/-- Data-retaining readiness for the exact internalized declaration list. -/
inductive DeclarationsReady
    (baseContext : Direct.Context)
    (unit : Surface.TranslationUnit) :
    List (Decl .impure) → Type where
  | nil :
      DeclarationsReady baseContext unit []
  | cons
      (headReady : DeclReady baseContext unit declaration)
      (tailReady : DeclarationsReady baseContext unit declarations) :
      DeclarationsReady baseContext unit (declaration :: declarations)

/-- The callable readiness of a member of a declaration list with callable readiness: with
`Certificate.declarations` (`Program/Unit.lean`, field `partialApplications`), every declaration of
the function section, so every body that `certify` takes, has its `CodeReady`, from which
`CodeReady.ofSurface` (`Simulation/Lexical/Ready.lean`) gives the partial-application readiness of
the body in the Clight model of the certified program. -/
theorem DeclarationsReady.declReady_of_mem {baseContext : Direct.Context}
    {unit : Surface.TranslationUnit} {declaration : Decl .impure} :
    {declarations : List (Decl .impure)} → DeclarationsReady baseContext unit declarations →
      declaration ∈ declarations → Nonempty (DeclReady baseContext unit declaration)
  | _ :: _, .cons headReady tailReady, member => by
      cases member with
      | head => exact ⟨headReady⟩
      | tail _ member => exact tailReady.declReady_of_mem member

private def checkDeclarations
    (baseContext : Direct.Context)
    (unit : Surface.TranslationUnit) (names : Definitions unit) :
    (declarations : List (Decl .impure)) →
      Except CheckError
        (DeclarationsReady baseContext unit declarations)
  | [] =>
      .ok .nil
  | declaration :: declarations => do
      let headReady ← checkDecl baseContext unit names declaration
      let tailReady ← checkDeclarations baseContext unit names declarations
      return .cons headReady tailReady

/--
Every partial application in the exact internalized section has a matching
callable occurrence in the exact emitted Surface-C unit.
-/
structure Certificate
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (unit : Surface.TranslationUnit) : Type where
  declarations :
    DeclarationsReady
      (resolved.context runtime) unit
      resolved.internalized.declarations.toList

/-- Run the complete finite callable-occurrence check. -/
@[no_expose] def check
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary)
    (unit : Surface.TranslationUnit) :
    Except CheckError (Certificate resolved runtime unit) := do
  let declarations ←
    checkDeclarations (resolved.context runtime) unit (definitions unit)
      resolved.internalized.declarations.toList
  return { declarations }

end CertiLean.EmitC.PartialApplicationCallableReadiness
