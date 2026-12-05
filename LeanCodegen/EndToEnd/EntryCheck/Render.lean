/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.EndToEnd.Evaluation

/-!
# The typed initialization sections render to the initialization text (every module)

**Scope.** Every module: every module name, emit environment and list of declarations.

`Evaluation.Stages` records two results of the emitter on the same declarations of a recording:
the typed sections `Clight.build r.moduleName r.emitEnvironment r.localDeclarations`, whose
rendering `GeneratedSections.render` is the text of the typed route, and the text
`Initialization.initializationAndMainText` of the same declarations, which is
`r.initializationText`. `sections_render` proves that the first renders to the second for every
module name, emit environment and declaration list, by the structure of the two emitters: each
declaration's statements (`declarationStatements_render`), the lists of them (`mapM_render`,
`localStatements_render`), the imported initializers (`importedCalls_render`,
`importedDeclarations_render`), the runtime call (`runtimeCall_render`), the phase and legacy
sections (`phaseSection_render`, `legacySection_render`), the module initializer
(`initialization_render`) and the entry point (`entryPoint_render`). The string equalities are
decided on character lists (`String.toList_injective`).

`render_eq_of_valid` is the field `render_eq` of `Evaluation.Checks` and
`Evaluation.DefinedChecks` for every valid evaluation (`Evaluation.Valid`), so that `render_eq`
needs no check of its own.

**Persistence.** For a parameterless declaration with an initializer, the typed builder
`declarationStatements` and the text emitter (`Initialization.markPersistentText`) both mark the
value persistent exactly when its type is an object type (`isObj`), as Lean 4.35's
`emitMarkPersistent` (EmitC.lean:982) does; at a type that is neither a scalar nor an object type,
such as `erased`, neither marks it.
-/

namespace LeanCodegen.EndToEnd.EntryCheck.Render

open Lean
open Lean.Compiler.LCNF
open Lean.Compiler.LCNF.ImpureType
open LeanCodegen.EmitC
open LeanCodegen.EmitC.InitializationClight

open Lean Meta Simp in
/-- `String.toList` of a string literal, or of the decimal text `Nat.repr n` of a numeral, is the
list literal `l` of its characters, with the proof `String.toList_ofList (l := l)`: a string
literal is `String.ofList l` by literal expansion, so the proof evaluates no UTF-8 encoding or
decoding (core's `String.reduceToList` gives the same list with no proof, by evaluation). -/
simproc toListLiteral (String.toList _) := fun e => do
  let_expr String.toList s ← e | return .continue
  let text ← match getStringValue? s with
    | some text => pure text
    | none =>
      let_expr Nat.repr n ← s | return .continue
      let some n ← getNatValue? n | return .continue
      pure n.repr
  let l := toExpr text.toList
  return .done { expr := l, proof? := some (mkApp (mkConst ``String.toList_ofList) l) }

/-- Decide an equality of rendered strings (or of `Except.ok` of them) on their character
lists, unfolding the renderings of the typed statements and the text emitter's lines; the
character lists of the literals come from `toListLiteral`, and core's `String.reduceAppend` is left
out, since it joins two literals into one by evaluation (the kernel would encode both). The list
appends are rewritten by `List.cons_append` and `List.nil_append` through proofs that are not
`rfl` (`Eq.trans _ rfl`), so `simp` rewrites them by a cast in the proof term and not by
definitional unfolding: with the `rfl` lemmas the kernel evaluates `List.append` on the character
lists at each rewrite. -/
macro "string_eq" : tactic =>
  `(tactic| ((try simp only [Except.ok.injEq]); apply String.toList_injective; simp [
  -String.reduceToList, -String.reduceAppend, toListLiteral,
  -List.cons_append, -List.nil_append, -List.singleton_append,
  fun {α : Type} (a : α) (as bs : List α) =>
    ((List.cons_append (a := a) (as := as) (bs := bs)).trans rfl : a :: as ++ bs = a :: (as ++ bs)),
  fun {α : Type} (bs : List α) => ((List.nil_append bs).trans rfl : [] ++ bs = bs),
  String.toList_append, String.toList_join, Statement.render, Surface.Expr.render,
  Direct.runtimeCall, Direct.runtimeFunction, resultValue, localExpr, global,
  InitializationClight.objectPointer, ioResultIsError,
  ioResultValue, builtinValue, okZero, zeroObject, integer, Initialization.withErrRetText,
  Initialization.line, Envelope.renderLines, String.intercalate_nil, String.intercalate_singleton,
  Surface.IntegerSuffix.render, renderStatements, withErrRet, decrementResult, markPersistent,
  assignIoValue, directInitialize, importedCall, unprototypedCall]))

/-- A scalar impure type is not an object type. -/
private theorem isObj_eq_false_of_isScalar {type : Lean.Expr} (scalar : type.isScalar = true) :
    type.isObj = false := by
  unfold Lean.Expr.isScalar at scalar
  split at scalar <;> first | rfl | (simp at scalar)

/-- The typed statements of one declaration render to its initialization text
(`Initialization.declarationInitializationText`), for every emit environment and declaration. -/
theorem declarationStatements_render {environment : Resolve.EmitEnvironment}
    {declaration : Decl .impure} {isBuiltin : Bool} {statements : List Statement}
    (built : declarationStatements environment declaration isBuiltin = .ok statements) :
    Initialization.declarationInitializationText environment declaration isBuiltin =
      .ok (renderStatements statements) := by
  unfold declarationStatements at built
  unfold Initialization.declarationInitializationText
  simp only [Initialization.isScalarType_eq, Initialization.isObjType_eq] at built ⊢
  cases hname : Resolve.cName environment declaration.name with
  | error e =>
      simp [hname, liftInitialization, Initialization.liftResolve, bind, Except.bind] at built
  | ok name =>
      simp only [hname, liftInitialization, Initialization.liftResolve, bind, Except.bind]
        at built ⊢
      cases hio : (isBuiltin && environment.isIOUnitBuiltinInitFn declaration.name ||
          environment.isIOUnitInitFn declaration.name)
      · cases hp : declaration.params.isEmpty
        · simp only [hio, hp, Bool.false_eq_true, ite_false, pure, Except.pure,
            Except.ok.injEq] at built ⊢
          subst built; rfl
        · cases hi : ((if isBuiltin = true then environment.builtinInitFnName? declaration.name
              else none) <|> environment.initFnName? declaration.name) with
          | none =>
              cases hc : (environment.isClosedTermName declaration.name ||
                  environment.isSimpleGroundDecl declaration.name)
              · simp only [hio, hp, hi, hc, Bool.false_eq_true, ite_false, ite_true] at built ⊢
                cases hn : Resolve.cInitName environment declaration.name with
                | error e => simp [hn] at built
                | ok initName =>
                    cases ht : ofImpureType declaration.type with
                    | error e => simp [hn, ht] at built
                    | ok type =>
                        simp only [hn, ht, pure, Except.pure, Except.ok.injEq] at built
                        subst built
                        unfold Initialization.markPersistentText
                        rw [Initialization.isObjType_eq]
                        cases hobj : declaration.type.isObj
                        · simp [pure, Except.pure]
                          string_eq
                        · simp [hname, pure, Except.pure, bind, Except.bind,
                            Initialization.liftResolve]
                          string_eq
              · simp only [hio, hp, hi, hc, Bool.false_eq_true, ite_false, ite_true, pure,
                  Except.pure, Except.ok.injEq] at built ⊢
                subst built; rfl
          | some initializer =>
              simp only [hio, hp, hi, Bool.false_eq_true, ite_false, ite_true] at built ⊢
              cases hn : Resolve.cName environment initializer with
              | error e => simp [hn] at built
              | ok initName =>
                  cases ht : ofImpureType declaration.type with
                  | error e => simp [hn, ht] at built
                  | ok type =>
                      simp only [hn, ht, pure, Except.pure, Except.ok.injEq] at built
                      subst built
                      cases hs : declaration.type.isScalar
                      · unfold Initialization.markPersistentText
                        rw [Initialization.isObjType_eq]
                        cases hobj : declaration.type.isObj
                        · simp [pure, Except.pure]
                          string_eq
                        · simp [hname, pure, Except.pure, bind, Except.bind,
                            Initialization.liftResolve]
                          string_eq
                      · simp [isObj_eq_false_of_isScalar hs, pure, Except.pure]
                        string_eq
      · simp only [hio, ite_true, pure, Except.pure, Except.ok.injEq] at built ⊢
        subst built
        string_eq

/-- The statements of the declarations that `select` keeps render to their texts, for every
list of declarations. -/
theorem mapM_render {environment : Resolve.EmitEnvironment} {select : Decl .impure → Bool}
    {isBuiltin : Bool} :
    ∀ {declarations : List (Decl .impure)} {statements : List (List Statement)},
      declarations.mapM (fun declaration =>
          if select declaration = true then declarationStatements environment declaration isBuiltin
          else pure []) = .ok statements →
      declarations.mapM (fun declaration =>
          if select declaration = true then
            Initialization.declarationInitializationText environment declaration isBuiltin
          else pure "") = .ok (statements.map renderStatements)
  | [], statements, built => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at built
      subst built; rfl
  | declaration :: declarations, statements, built => by
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at built ⊢
      cases hselect : select declaration
      · simp only [hselect, Bool.false_eq_true, ite_false] at built ⊢
        split at built
        · cases built
        · next rest tail =>
            simp only [Except.ok.injEq] at built
            subst built
            have tailText := mapM_render tail
            simp only [pure, Except.pure] at tailText
            simp only [tailText, List.map_cons]
            rfl
      · simp only [hselect, ite_true] at built ⊢
        split at built
        · cases built
        · next first head =>
            rw [declarationStatements_render head]
            split at built
            · cases built
            · next rest tail =>
                simp only [Except.ok.injEq] at built
                subst built
                have tailText := mapM_render tail
                simp only [pure, Except.pure] at tailText
                simp only [tailText, List.map_cons]

/-- Rendering a flattened list of statement lists is the concatenation of their renderings. -/
theorem renderStatements_flatten (statements : List (List Statement)) :
    String.join (statements.map renderStatements) = renderStatements statements.flatten := by
  induction statements with
  | nil => rfl
  | cons first rest ih =>
      simp only [List.map_cons, List.flatten_cons, String.join_cons, ih, renderStatements,
        List.map_append, String.join_append]

/-- The typed statements of the local declarations render to their initialization text. -/
theorem localStatements_render {environment : Resolve.EmitEnvironment}
    {declarations : List (Decl .impure)} {phases : IRPhases} {statements : List Statement}
    (built : localStatements environment declarations phases = .ok statements) :
    Initialization.localInitializationsText environment declarations phases =
      .ok (renderStatements statements) := by
  unfold localStatements at built
  unfold Initialization.localInitializationsText
  simp only [bind, Except.bind, pure, Except.pure] at built ⊢
  split at built
  · cases built
  · next parts mapped =>
      simp only [Except.ok.injEq] at built
      subst built
      have text := mapM_render (select := fun declaration => phases == .all ||
        ((phases == .comptime) == environment.isMarkedMeta declaration.name)) mapped
      simp only [pure, Except.pure] at text
      simp only [text, renderStatements_flatten]

/-- Rendering two statement lists one after the other is the concatenation of their
renderings. -/
theorem renderStatements_append (first second : List Statement) :
    renderStatements (first ++ second) = renderStatements first ++ renderStatements second := by
  simp only [renderStatements, List.map_append, String.join_append]

/-- The calls of the initializers of the imported modules render to their text
(`Initialization.importedCallsText`). -/
theorem importedCalls_render (functions : List String) :
    renderStatements (functions.flatMap importedCall) =
      Initialization.importedCallsText functions := by
  induction functions with
  | nil => rfl
  | cons function rest ih =>
      rw [List.flatMap_cons, renderStatements_append, ih]
      unfold Initialization.importedCallsText
      rw [List.map_cons, String.join_cons]
      congr 1
      string_eq

/-- The declarations of the initializers of the imported modules render to their text. -/
theorem importedDeclarations_render (functions : List String) :
    String.join (functions.map importedDeclarationText) =
      Initialization.importedForwardDeclarationsText functions := by
  induction functions with
  | nil => rfl
  | cons function rest ih =>
      unfold Initialization.importedForwardDeclarationsText at ih ⊢
      rw [List.map_cons, List.map_cons, String.join_cons, String.join_cons, ih]
      congr 1
      simp only [importedDeclarationText, Initialization.line]
      string_eq

/-- The optional call of the runtime initializer renders to its text. -/
theorem runtimeCall_render (runtime : Option String) :
    renderStatements (runtimeInitializationCall runtime) =
      Initialization.runtimeInitializationCallText runtime := by
  cases runtime with
  | none => rfl
  | some function =>
      simp only [runtimeInitializationCall, Initialization.runtimeInitializationCallText]
      string_eq

set_option maxRecDepth 8000 in
/-- The phase section of the module initializer renders to its text. -/
theorem phaseSection_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)} {phases : IRPhases} {part : Section}
    (built : phaseSection moduleName environment declarations phases = .ok part) :
    Initialization.phaseInitializationText moduleName environment declarations phases =
      .ok part.render := by
  unfold phaseSection at built
  unfold Initialization.phaseInitializationText
  simp only [bind, Except.bind, pure, Except.pure, liftInitialization] at built ⊢
  cases himported : Initialization.importedInitializationFunctions environment phases with
  | error e => simp [himported] at built
  | ok functions =>
      simp only [himported] at built ⊢
      split at built
      · cases built
      · next locals built_locals =>
          simp only [Except.ok.injEq] at built
          subst built
          rw [localStatements_render built_locals]
          simp only [Section.render, renderStatements_append, importedCalls_render,
            runtimeCall_render, importedDeclarations_render]
          string_eq

set_option maxRecDepth 8000 in
/-- The legacy section of the module initializer renders to its text. -/
theorem legacySection_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {part : Section} (built : legacySection moduleName environment = .ok part) :
    Initialization.legacyInitializationText moduleName environment = .ok part.render := by
  unfold legacySection at built
  unfold Initialization.legacyInitializationText
  simp only [bind, Except.bind, pure, Except.pure, liftInitialization] at built ⊢
  cases himported : Initialization.importedInitializationFunctions environment .all with
  | error e => simp [himported] at built
  | ok functions =>
      simp only [himported, Except.ok.injEq] at built ⊢
      subst built
      simp only [Section.render, renderStatements_append, importedCalls_render,
        importedDeclarations_render, Initialization.runtimeInitializationDeclarationText]
      string_eq

/-- The typed module initializer (`InitializationClight.build`) renders to the text of the
module initializations (`Initialization.moduleInitializationsText`), for every module. -/
theorem initialization_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)} {program : Program}
    (built : InitializationClight.build moduleName environment declarations = .ok program) :
    Initialization.moduleInitializationsText moduleName environment declarations =
      .ok program.render := by
  unfold InitializationClight.build at built
  unfold Initialization.moduleInitializationsText
  cases hmodule : environment.isModule
  · simp only [hmodule, Bool.false_eq_true, ite_false, bind, Except.bind, pure,
      Except.pure] at built ⊢
    split at built
    · cases built
    · next all hall =>
        simp only [Except.ok.injEq] at built
        subst built
        rw [phaseSection_render hall]
        simp [Program.render]
  · simp only [hmodule, ite_true, bind, Except.bind, pure, Except.pure] at built ⊢
    split at built
    · cases built
    · next runtime hruntime =>
        split at built
        · cases built
        · next comptime hcomptime =>
            split at built
            · cases built
            · next legacy hlegacy =>
                simp only [Except.ok.injEq] at built
                subst built
                rw [phaseSection_render hruntime, phaseSection_render hcomptime,
                  legacySection_render hlegacy]
                simp [Program.render, String.append_assoc]

section LawfulBEqFirst

/- `simp` closes `x == x` with `BEq.rfl`, whose `ReflBEq` instance for a decidable equality Lean finds through
`EquivBEq.toReflBEq` and `Std.LawfulBEqOrd.equivBEq` first, and so names `Std.TransCmp`, `Std.LawfulOrderOrd` and
four more Std order classes. The local instances below find it through `LawfulBEq.toReflBEq` and the decidable
equality's `instLawfulBEq` instead. -/
attribute [local instance high] LawfulBEq.toReflBEq instLawfulBEq instEquivBEqOfLawfulBEq

set_option maxRecDepth 8000 in
/-- The typed entry point (`EntryPointClight.build`) renders to the text of `main`
(`Initialization.mainText`), for every declaration of `main`. -/
theorem entryPoint_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declaration : Decl .impure} {program : EntryPointClight.Program}
    (built : EntryPointClight.build moduleName environment declaration = .ok program) :
    Initialization.mainText moduleName environment declaration = .ok program.render := by
  unfold EntryPointClight.build at built
  unfold Initialization.mainText
  simp only [bind, Except.bind, pure, Except.pure, EntryPointClight.liftInitialization] at built ⊢
  cases hvalue : declaration.value with
  | code code =>
      simp only [hvalue] at built ⊢
      unfold EntryPointClight.MainArity.ofParameterCount at built
      cases hexit : Initialization.mainHasExitCode environment with
      | error e =>
          by_cases hone : declaration.params.size = 1
          · simp [hone, hexit] at built
          · by_cases htwo : declaration.params.size = 2
            · simp [htwo, hexit] at built
            · simp [hone, htwo] at built
      | ok hasExitCode =>
          by_cases hone : declaration.params.size = 1
          · simp [hone, hexit] at built ⊢
            subst built
            cases hasExitCode <;>
              simp [EntryPointClight.Program.render, EntryPointClight.Program.runMainBody,
                EntryPointClight.windowsBoundary, Initialization.line]
          · by_cases htwo : declaration.params.size = 2
            · simp [htwo, hexit] at built ⊢
              subst built
              cases hasExitCode <;>
                simp [EntryPointClight.Program.render, EntryPointClight.Program.runMainBody,
                  EntryPointClight.windowsBoundary]
            · simp [hone, htwo] at built
  | _ => simp [hvalue] at built

end LawfulBEqFirst

/-- **The typed sections render to the initialization text.** For every module name, emit
environment and declaration list, the sections that `Clight.build` produces render to the text
`Initialization.initializationAndMainText`. -/
theorem sections_render {moduleName : Name} {environment : Resolve.EmitEnvironment}
    {declarations : Array (Decl .impure)} {sections : Clight.GeneratedSections}
    (built : Clight.build moduleName environment declarations = .ok sections) :
    Initialization.initializationAndMainText moduleName environment declarations =
      .ok sections.render := by
  unfold Clight.build at built
  unfold Initialization.initializationAndMainText Initialization.optionalMainText
  cases hinitialization : InitializationClight.build moduleName environment declarations with
  | error e => simp [hinitialization, bind, Except.bind, Clight.liftInitialization] at built
  | ok initialization =>
      rw [initialization_render hinitialization]
      simp only [hinitialization, bind, Except.bind, pure, Except.pure,
        Clight.liftInitialization] at built ⊢
      split at built
      · next main hmain =>
          simp only [hmain]
          cases hentry : EntryPointClight.build moduleName environment main with
          | error e =>
              simp [hentry, Functor.map, Except.map, Clight.liftEntryPoint] at built
          | ok entry =>
              simp only [hentry, Functor.map, Except.map, Clight.liftEntryPoint,
                Except.ok.injEq] at built
              subst built
              rw [entryPoint_render hentry]
              rfl
      · next hmain =>
          simp only [hmain, Except.ok.injEq] at built ⊢
          subst built
          simp [Clight.GeneratedSections.render]

/-- The typed sections of a valid evaluation render to the initialization text of the
recording. -/
theorem render_eq_of_valid {cfg : Config} {r : Recording} {e : Evaluation}
    (valid : e.Valid cfg r) :
    e.sections.render = r.initializationText :=
  Except.ok.inj ((sections_render valid.stages.build_eq).symm.trans
    valid.stages.initialization_eq)

end LeanCodegen.EndToEnd.EntryCheck.Render
