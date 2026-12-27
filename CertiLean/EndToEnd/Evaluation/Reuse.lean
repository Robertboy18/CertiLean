/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Evaluation

/-!
# Reuse successful function evaluations during emission and lowering

For each declaration the pipeline already computes a C definition and its
Clight lowering, passing the outgoing string table to the next declaration.
`evaluateFunctions_reuse` identifies both lists exactly, preserving order,
omitted definitions, public names and string globals. The remaining checks
still run on the declarations, the file header and the initialization code.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF CertiLean.EmitC CertiLean.EmitC.ToClight

/-- The ordered function definitions, omitting declarations with no body. -/
private def definitionItems (fs : List FunctionEvaluation) : List Surface.ExternalItem :=
  fs.map fun f => .functionDefinition f.definition

/-- Assemble the checked functions and continue with the remaining items
using the outgoing string table of the last function. -/
private def lowerBodies (ctx : ToClight.Context) (names : List String)
    (after : List Surface.ExternalItem) : List FunctionEvaluation → StringTable →
      Result LoweredTranslationUnit
  | [], table => lowerItems ctx names after table
  | f :: fs, _ => do
      let tail ← lowerBodies ctx names after fs f.lowered.stringTable
      let some id := ctx.identifier f.definition.name
        | throw (.missingIdentifier f.definition.name)
      return {
        definitions := (id, .function (.internal f.lowered.function)) :: tail.definitions
        publicNames := if linkageIsPublic f.definition.linkage then id :: tail.publicNames
          else tail.publicNames
        stringTable := tail.stringTable
        stringGlobals := f.lowered.stringGlobals ++ tail.stringGlobals }

/-- The exact result of emission and of continuing the lowering after an
arbitrary sequence of declarations, starting with any string table. -/
private theorem evaluateFunctions_reuse {ctx : ToClight.Context} {base : Direct.Context}
    {ds : List (Decl .impure)} {s : StringTable} {fs : List FunctionEvaluation}
    (checked : evaluateFunctions ctx base ds s = .ok fs) :
    Direct.emitDefinitionList base ds = .ok (definitionItems fs) ∧
    ∀ names after, lowerItems ctx names (definitionItems fs ++ after) s =
      lowerBodies ctx names after fs s := by
  induction ds generalizing fs s with
  | nil =>
    cases checked
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [evaluateFunctions] at checked
    rw [Direct.emitDefinitionList]
    rcases emit : Direct.emitFunctionDefinition base x with error | _ | definition
    · simp [emit] at checked
    · simp only [emit] at checked
      obtain ⟨emitted, lowered⟩ := ih checked
      rw [emitted]
      exact ⟨rfl, lowered⟩
    · simp only [emit] at checked
      cases lower : ToClight.lowerFunction ctx definition s with
      | error => simp [lower] at checked
      | ok lowered =>
        simp only [lower] at checked
        cases tail : evaluateFunctions ctx base xs lowered.stringTable with
        | error => simp [tail] at checked
        | ok rest =>
          simp only [tail] at checked
          cases checked
          obtain ⟨emitted, loweredTail⟩ := ih tail
          rw [emitted]
          refine ⟨rfl, ?_⟩
          intro names after
          rw [lowerBodies]
          change lowerItems ctx names (.functionDefinition definition ::
            (definitionItems rest ++ after)) s = _
          rw [lowerItems, lower]
          simp only [lower_monad_simps, loweredTail names after]
          cases ctx.identifier definition.name <;> rfl

/-- The declaration part of the emitted unit, in compiler order. -/
private def declarations (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Except Direct.Error (List Surface.ExternalItem) :=
  let names := resolved.internalized.declarations.toList.map (·.name)
  Direct.emitDeclarationList (resolved.context runtime) (resolved.otherModuleNames ++ names)

/-- Emit the declarations and append the function items from the checked evaluations. -/
@[no_expose] def emitWithDefinitions (resolved : Resolve.FunctionSection) (runtime : Resolve.RuntimeBoundary)
    (fs : List FunctionEvaluation) : Except Direct.Error Surface.TranslationUnit := do
  let front ← declarations resolved runtime
  return { items := front ++ fs.map fun f => .functionDefinition f.definition }

/-- The declaration prefix before the function definitions of a checked unit. -/
def declarationPrefix (unit : Surface.TranslationUnit) (fs : List FunctionEvaluation) :
    List Surface.ExternalItem :=
  unit.items.take (unit.items.length - fs.length)

/-- A successful emission splits exactly at the first checked body. -/
theorem emitWithDefinitions_items {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary} {fs : List FunctionEvaluation}
    {unit : Surface.TranslationUnit}
    (h : emitWithDefinitions resolved runtime fs = .ok unit) :
    unit.items = declarationPrefix unit fs ++
      fs.map fun f => Surface.ExternalItem.functionDefinition f.definition := by
  lowering_cases h [emitWithDefinitions] with front
  subst unit
  simp [declarationPrefix]

/-- The checked evaluations give the entire definition list, so the reconstructed section
agrees with the original emission, including failure of a declaration. -/
theorem emitWithDefinitions_eq {context : ToClight.Context} {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary} {table : ToClight.StringTable}
    {fs : List FunctionEvaluation}
    (checked : evaluateFunctions context (resolved.context runtime)
      resolved.internalized.declarations.toList table = .ok fs) :
    resolved.emit runtime = emitWithDefinitions resolved runtime fs := by
  unfold Resolve.FunctionSection.emit Direct.emitFunctionSection emitWithDefinitions
  rw [(evaluateFunctions_reuse checked).1]
  rfl

/-- Declaration lowering depends on later declarations of the same prototype.
Only separate the prefix when the suffix does not redeclare any of them. -/
private def frontOK (after : List Surface.ExternalItem) : List Surface.ExternalItem → Bool
  | [] => true
  | .functionDeclaration d :: xs => !redeclares after d && frontOK after xs
  | .globalDefinition _ :: xs => frontOK after xs
  | _ => false

/-- A prefix of prototypes and globals contributes no string globals.
It leaves the string table passed to the function definitions unchanged. -/
private def combine (front tail : LoweredTranslationUnit) : LoweredTranslationUnit where
  definitions := front.definitions ++ tail.definitions
  publicNames := front.publicNames ++ tail.publicNames
  stringTable := tail.stringTable
  stringGlobals := tail.stringGlobals

/-- Appending definitions and a suffix that does not redeclare `d`
preserves the decision to emit its prototype. -/
private theorem noLateDeclaration {after : List Surface.ExternalItem}
    {d : Surface.FunctionDeclaration} (ok : redeclares after d = false)
    (xs : List Surface.ExternalItem) (fs : List FunctionEvaluation) :
    redeclares (xs ++ (definitionItems fs ++ after)) d = redeclares xs d := by
  unfold redeclares at ok ⊢
  simp only [List.any_append, ok, Bool.or_false]
  simp [definitionItems, List.any_map]

/-- Prefix declarations and globals lower independently of the bodies when
the trailing initialization code introduces no matching prototype. -/
private theorem lowerFront {ctx : ToClight.Context} {names : List String} {s : StringTable}
    {xs after : List Surface.ExternalItem} {fs : List FunctionEvaluation}
    {front tail : LoweredTranslationUnit}
    (ok : frontOK after xs = true)
    (head : lowerItems ctx names xs s = .ok front)
    (body : lowerItems ctx names (definitionItems fs ++ after) s = .ok tail) :
    lowerItems ctx names (xs ++ (definitionItems fs ++ after)) s = .ok (combine front tail) := by
  induction xs generalizing front with
  | nil => cases head; exact body
  | cons x xs ih =>
    cases x with
    | functionDeclaration d =>
      simp only [frontOK, Bool.and_eq_true, Bool.not_eq_true'] at ok
      lowering_cases head [lowerItems] with rest skipped item
      · subst front
        rw [List.cons_append, lowerItems, ih ok.2 hrest, noLateDeclaration ok.1]
        simp only [lower_monad_simps, ite_eq_left hskipped]
        rfl
      · subst front
        rw [List.cons_append, lowerItems, ih ok.2 hrest, noLateDeclaration ok.1]
        simp only [lower_monad_simps, ite_eq_right hskipped, hitem, combine]
        split <;> rfl
    | globalDefinition d =>
      lowering_cases head [lowerItems] with item rest
      subst front
      rw [List.cons_append, lowerItems, hitem, ih ok hrest]
      simp only [lower_monad_simps, combine]
      split <;> rfl
    | _ => contradiction

/-- Reuse the exact function lowerings between the two sections.
Run the ordinary item lowering if the declaration prefix is not independent. -/
private def lowerKnownItems (ctx : ToClight.Context) (names : List String)
    (front : List Surface.ExternalItem) (fs : List FunctionEvaluation)
    (after : List Surface.ExternalItem) : Result LoweredTranslationUnit :=
  if frontOK after front then do
    let a ← lowerItems ctx names front {}
    let b ← lowerBodies ctx names after fs {}
    return combine a b
  else lowerItems ctx names (front ++ (definitionItems fs ++ after)) {}

/-- Both paths produce the ordinary lowering of the complete item list. -/
private theorem lowerKnownItems_ok {ctx : ToClight.Context} {base : Direct.Context}
    {names : List String} {ds : List (Decl .impure)} {fs : List FunctionEvaluation}
    {front after : List Surface.ExternalItem} {lowered : LoweredTranslationUnit}
    (checked : evaluateFunctions ctx base ds {} = .ok fs)
    (lower : lowerKnownItems ctx names front fs after = .ok lowered) :
    lowerItems ctx names (front ++ (definitionItems fs ++ after)) {} = .ok lowered := by
  unfold lowerKnownItems at lower
  split at lower
  next ok =>
    lowering_cases lower with a b
    subst lowered
    exact lowerFront ok ha (((evaluateFunctions_reuse checked).2 names after).trans hb)
  next => exact lower

/-- Lower the translation unit, reusing the function bodies and checking its
headers and every initializer address against all its definitions. -/
@[no_expose] def lowerWithDefinitions (ctx : ToClight.Context) (front : List Surface.ExternalItem)
    (fs : List FunctionEvaluation) (after : List Surface.ExternalItem) :
    Result LoweredTranslationUnit := do
  let items := front ++ (definitionItems fs ++ after)
  checkHeaderRedeclarations ctx items
  let lowered ← lowerKnownItems ctx (definedFunctionNames items) front fs after
  let bodies ← headerDefinitions ctx items
  match unresolvedAddresses lowered.definitions with
  | [] => return {
      definitions := bodies ++ lowered.definitions
      publicNames := lowered.publicNames.reverse
      stringTable := lowered.stringTable
      stringGlobals := lowered.stringGlobals }
  | identifiers => throw (.unresolvedAddress identifiers)

/-- The checked result is the exact translation-unit lowering, including
function linkage, header bodies, string allocation and public-name order. -/
theorem lowerWithDefinitions_ok {ctx : ToClight.Context} {base : Direct.Context}
    {ds : List (Decl .impure)} {fs : List FunctionEvaluation}
    {front after : List Surface.ExternalItem} {lowered : LoweredTranslationUnit}
    {unit : Surface.TranslationUnit}
    (checked : evaluateFunctions ctx base ds {} = .ok fs)
    (layout : unit.items =
      front ++ ((fs.map fun f => Surface.ExternalItem.functionDefinition f.definition) ++ after))
    (lower : lowerWithDefinitions ctx front fs after = .ok lowered) :
    lowerTranslationUnit ctx unit = .ok lowered := by
  change unit.items = front ++ (definitionItems fs ++ after) at layout
  lowering_cases lower [lowerWithDefinitions] with ready items bodies addresses
  subst lowered
  simp only [lowerTranslationUnit, layout, hready, lowerKnownItems_ok checked hitems, hbodies,
    haddresses, lower_monad_simps]
  rfl

end CertiLean.EndToEnd
