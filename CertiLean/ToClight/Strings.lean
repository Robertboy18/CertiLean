/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.ToClight.Function

/-!
# Generated-string registration and the relations it preserves

The checked Surface-C to Clight lowerer carries a translation-unit-wide table of generated string
literals. Expressions may reuse an existing entry or add one entry together with its backing
global. All other lowering operations leave those two collections unchanged.

A string relation (`StringRelation`) is a relation between lowering states that is transitive and
holds whenever the string table entries and the generated strings are unchanged. It is closed
under registration at a context (`RegisterClosed`) when it also relates a state to the state that
`registerString` produces when it adds a new entry under the resolved name `__stringlit_N`. Every
string relation is a lowering relation (`StringRelation.loweringRelation`), so the expression-level
preservation theorems of every lowering relation apply to it; the statement- and function-level
ones from `addLocal_preservesRelation` through `functionComputation_preservesRelation` are proved
here once by composition (and it is closed under local declarations and restoring the local stack,
`StringRelation.declareClosed` and `restoreClosed`, so the statement-level ones apply too): every successful run of the stateful part of checked lowering
relates its input and output states by every string relation closed under registration.

The registry extension (`StringRegistryExtension`: old entries and generated strings stay, every
new entry is a generated string) is such a relation at every context. Function, item and
translation-unit consequences of it are kept here so literal simulations can refer to one compiler
invariant rather than reconstructing state histories locally.
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/--
One checked-lowering state extends another string registry when old entries
and backing globals remain present, and every entry not inherited from the
input is backed by the output's generated-string list.
-/
structure StringRegistryExtension (initialState finalState : State) : Prop where
  entries :
    ∀ entry,
      entry ∈ initialState.stringTable.entries →
        entry ∈ finalState.stringTable.entries
  newStrings :
    ∀ entry,
      entry ∈ initialState.newStrings →
        entry ∈ finalState.newStrings
  covered :
    ∀ entry,
      entry ∈ finalState.stringTable.entries →
        entry ∈ initialState.stringTable.entries ∨
          entry ∈ finalState.newStrings

namespace StringRegistryExtension

/-- String-registry extension is transitive: if `initialState` extends to `middleState` and `middleState` to
`finalState`, then `initialState` extends to `finalState`. -/
theorem trans
    {initialState middleState finalState : State}
    (head : StringRegistryExtension initialState middleState)
    (tail : StringRegistryExtension middleState finalState) :
    StringRegistryExtension initialState finalState := by
  constructor
  · intro entry member
    exact tail.entries entry (head.entries entry member)
  · intro entry member
    exact tail.newStrings entry (head.newStrings entry member)
  · intro entry member
    rcases tail.covered entry member with middleMember | finalGenerated
    · rcases head.covered entry middleMember with
        initialMember | middleGenerated
      · exact Or.inl initialMember
      · exact Or.inr (tail.newStrings entry middleGenerated)
    · exact Or.inr finalGenerated

/--
Preservation of the registry projections yields a registry extension.
-/
theorem ofProjections
    {initialState finalState : State}
    (entries :
      finalState.stringTable.entries =
        initialState.stringTable.entries)
    (newStrings :
      finalState.newStrings = initialState.newStrings) :
    StringRegistryExtension initialState finalState := by
  constructor
  · intro entry member
    rw [entries]
    exact member
  · intro entry member
    rw [newStrings]
    exact member
  · intro entry member
    exact Or.inl (entries ▸ member)

end StringRegistryExtension

/-- A relation between lowering states that is transitive and holds whenever the string table
entries and the generated strings of the two states agree. -/
class StringRelation (relation : State → State → Prop) : Prop where
  trans :
    ∀ {initialState middleState finalState : State},
      relation initialState middleState → relation middleState finalState →
        relation initialState finalState
  ofProjections :
    ∀ {initialState finalState : State},
      finalState.stringTable.entries = initialState.stringTable.entries →
        finalState.newStrings = initialState.newStrings →
          relation initialState finalState

variable {relation : State → State → Prop} [StringRelation relation]

/-- Every string relation is a lowering relation: a fresh temporary leaves the string table and the
generated strings unchanged. -/
instance StringRelation.loweringRelation : LoweringRelation relation where
  refl _ := StringRelation.ofProjections rfl rfl
  trans := StringRelation.trans
  fresh _ _ _ := StringRelation.ofProjections rfl rfl

/-- The registry extension is a string relation. -/
instance StringRegistryExtension.stringRelation : StringRelation StringRegistryExtension where
  trans := StringRegistryExtension.trans
  ofProjections := StringRegistryExtension.ofProjections

/-- The registry extension is closed under string registration at every context: the new entry is
also the new generated string. -/
instance StringRegistryExtension.registerClosed (context : Context) :
    RegisterClosed context StringRegistryExtension where
  register _ _ _ _ := {
    entries := fun _ member => List.mem_cons_of_mem _ member
    newStrings := fun _ member => List.mem_cons_of_mem _ member
    covered := fun _ member => by
      rcases List.mem_cons.mp member with rfl | inherited
      · exact Or.inr List.mem_cons_self
      · exact Or.inl inherited }

/-- The identifier returned by string registration names that exact value. -/
theorem registerString_result_mem
    {context : Context}
    {initialState finalState : State}
    {value : String}
    {identifier : Clight.Ident}
    (lowered :
      (registerString context value).run initialState =
        .ok (identifier, finalState)) :
    (value, identifier) ∈ finalState.stringTable.entries := by
  rw [registerString, Utf8.beq_eq] at lowered
  -- The predicate names the instance of `registerString`'s comparison after `Utf8.beq_eq`, `instBEqOfDecidableEq`
  -- over `instDecidableEqString`: `==` on strings would name `String.instLinearOrderPackage` at Lean 4.36, and
  -- `of_decide_eq_true` below needs no `LawfulBEq String` instance (Lean 4.36 derives that one from the same package).
  cases hfind :
      initialState.stringTable.entries.find?
        (fun entry => @BEq.beq String instBEqOfDecidableEq entry.1 value) with
  | some entry =>
      obtain ⟨existingValue, existingIdentifier⟩ := entry
      have member :=
        List.mem_of_find?_eq_some hfind
      have predicateTrue :
          @BEq.beq String instBEqOfDecidableEq (existingValue, existingIdentifier).1 value = true :=
        List.find?_some
          (p := fun entry : String × Clight.Ident => @BEq.beq String instBEqOfDecidableEq entry.1 value)
          (a := (existingValue, existingIdentifier))
          (l := initialState.stringTable.entries)
          hfind
      have valueEq :
          existingValue = value :=
        of_decide_eq_true predicateTrue
      simp [hfind] at lowered
      cases lowered
      simpa [valueEq] using member
  | none =>
      cases hidentifier :
          context.identifier
            ("__stringlit_" ++
              initialState.stringTable.nextIndex.repr) with
      | none =>
          simp [hfind, resolveIdentifier,
            hidentifier] at lowered
          change
            Except.error
                (Error.missingIdentifier
                  ("__stringlit_" ++
                    initialState.stringTable.nextIndex.repr)) =
              Except.ok (identifier, finalState) at lowered
          cases lowered
      | some generatedIdentifier =>
          simp [hfind, resolveIdentifier,
            hidentifier] at lowered
          cases lowered
          exact List.mem_cons_self

/-- `addLocal binding` preserves every string relation. -/
theorem addLocal_preservesRelation (binding : LocalBinding) :
    PreservesRelation relation (addLocal binding) := by
  intro initialState result finalState lowered
  simp [addLocal, getThe, MonadState.get, MonadStateOf.get,
    MonadExcept.throw, MonadExceptOf.throw, throwThe, modify,
    MonadState.modifyGet, MonadStateOf.modifyGet,
    StateT.get, StateT.run, StateT.bind,
    Bind.bind, Pure.pure, Except.bind, Except.pure] at lowered
  split at lowered
  · cases lowered
  · cases lowered
    exact StringRelation.ofProjections rfl rfl

/-- `addDeclaredLocal binding` preserves every string relation. -/
theorem addDeclaredLocal_preservesRelation
    (binding : LocalBinding) :
    PreservesRelation relation (addDeclaredLocal binding) := by
  rw [addDeclaredLocal]
  exact (addLocal_preservesRelation binding).bind fun _ =>
    match binding.kind with
    | .variable => by
        intro initialState result finalState lowered
        simp [modify, MonadState.modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, StateT.run] at lowered
        cases lowered
        exact StringRelation.ofProjections rfl rfl
    | .temporary => by
        intro initialState result finalState lowered
        simp [modify, MonadState.modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, StateT.run] at lowered
        cases lowered
        exact StringRelation.ofProjections rfl rfl

/-- Every string relation survives restoring the local-binding stack, which leaves the string table and
the generated strings unchanged. -/
instance StringRelation.restoreClosed : RestoreClosed relation where
  restore preserves := StringRelation.trans preserves (StringRelation.ofProjections rfl rfl)

/-- Every string relation is preserved by every local declaration. -/
instance StringRelation.declareClosed : DeclareClosed relation where
  declare := addDeclaredLocal_preservesRelation

/-- `addParameter context parameter` preserves every string relation. -/
theorem addParameter_preservesRelation
    (context : Context) (parameter : Surface.Parameter) :
    PreservesRelation relation (addParameter context parameter) := by
  cases hname : parameter.name with
  | none =>
      simp [addParameter, hname]
      exact PreservesRelation.throw _
  | some name =>
      rw [addParameter]
      simp only [hname]
      exact
        (resolveIdentifier_preservesRelation context name).bind
          fun _ =>
            (PreservesRelation.lift
              (ofType context parameter.type)).bind fun type =>
                (addLocal_preservesRelation {
                  sourceName := name
                  identifier := _
                  type := type
                  kind := .variable
                }).bind fun _ =>
                  PreservesRelation.pure _

/-- Adding all `parameters` with `addParameter context` preserves every string relation. -/
theorem addParameters_preservesRelation
    (context : Context) (parameters : List Surface.Parameter) :
    PreservesRelation relation
      (parameters.mapM (addParameter context)) := by
  induction parameters with
  | nil =>
      rw [List.mapM_nil]
      exact PreservesRelation.pure _
  | cons parameter parameters ih =>
      rw [List.mapM_cons]
      exact
        (addParameter_preservesRelation
          context parameter).bind fun _ =>
            ih.bind fun _ =>
              PreservesRelation.pure _

/-- The stateful part of checked lowering for one Surface-C function. -/
def functionComputation
    (context : Context)
    (definition : Surface.FunctionDefinition) :
    LowerM
      (List (Clight.Ident × Clight.CType) × Clight.Statement) := do
  let parameters ← definition.parameters.mapM (addParameter context)
  let body ← lowerStatements context definition.body
  pure (parameters, Clight.Statement.sourceSeq body)

/-- `functionComputation context definition` preserves every string relation. -/
theorem functionComputation_preservesRelation
    (context : Context)
    [RegisterClosed context relation]
    (definition : Surface.FunctionDefinition) :
    PreservesRelation relation
      (functionComputation context definition) := by
  unfold functionComputation
  exact
    (addParameters_preservesRelation
      context definition.parameters).bind fun _ =>
        (lowerStatements_preservesRelation
          context definition.body).bind fun _ =>
            PreservesRelation.pure _

/--
The exact registry state hidden by `lowerFunction`'s result packaging.
-/
structure FunctionRegistryCertificate
    (context : Context)
    (definition : Surface.FunctionDefinition)
    (inputStringTable : StringTable)
    (lowered : LoweredFunction) : Type where
  parameters : List (Clight.Ident × Clight.CType)
  body : Clight.Statement
  finalState : State
  computation :
    (functionComputation context definition).run
        { stringTable := inputStringTable } =
      .ok ((parameters, body), finalState)
  stringTable :
    lowered.stringTable = finalState.stringTable
  stringGlobals :
    lowered.stringGlobals =
      finalState.newStrings.reverse.map
        fun (value, identifier) =>
          stringGlobal context identifier value

namespace FunctionRegistryCertificate

/-- If `lowerFunction context definition inputStringTable` returns `lowered`, a `FunctionRegistryCertificate` exists for
that run. -/
theorem ofLowering
    {context : Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : StringTable}
    {lowered : LoweredFunction}
    (lowering :
      lowerFunction context definition inputStringTable =
        .ok lowered) :
    Nonempty
      (FunctionRegistryCertificate
        context definition inputStringTable lowered) := by
  change
    (do
      let ((parameters, body), state) ←
        (functionComputation context definition).run
          { stringTable := inputStringTable }
      let resultType ← ofType context definition.result
      pure ({
        function := {
          returnType := resultType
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
      } : LoweredFunction)) = .ok lowered at lowering
  cases computation :
      (functionComputation context definition).run
        { stringTable := inputStringTable } with
  | error error =>
      rw [computation] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      cases lowering
  | ok result =>
      obtain ⟨output, finalState⟩ := result
      obtain ⟨parameters, body⟩ := output
      rw [computation] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      cases resultType : ofType context definition.result with
      | error error =>
          rw [resultType] at lowering
          cases lowering
      | ok clightResult =>
          rw [resultType] at lowering
          injection lowering with loweredEq
          subst lowered
          exact ⟨{
            parameters := parameters
            body := body
            finalState := finalState
            computation := computation
            stringTable := rfl
            stringGlobals := rfl
          }⟩

/-- Every input-table entry survives successful function lowering. -/
theorem inputEntryMember
    {context : Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : StringTable}
    {lowered : LoweredFunction}
    (certificate :
      FunctionRegistryCertificate
        context definition inputStringTable lowered)
    {entry : String × Clight.Ident}
    (member : entry ∈ inputStringTable.entries) :
    entry ∈ lowered.stringTable.entries := by
  rw [certificate.stringTable]
  exact
    (functionComputation_preservesRelation (relation := StringRegistryExtension)
      context definition
      { stringTable := inputStringTable }
      (certificate.parameters, certificate.body)
      certificate.finalState certificate.computation).entries
        entry member

/--
Every function-output registry entry is inherited or has an exact generated
Clight global in that function's output.
-/
theorem entryCovered
    {context : Context}
    {definition : Surface.FunctionDefinition}
    {inputStringTable : StringTable}
    {lowered : LoweredFunction}
    (certificate :
      FunctionRegistryCertificate
        context definition inputStringTable lowered)
    {value : String}
    {identifier : Clight.Ident}
    (member :
      (value, identifier) ∈ lowered.stringTable.entries) :
    (value, identifier) ∈ inputStringTable.entries ∨
      stringGlobal context identifier value ∈
        lowered.stringGlobals := by
  have finalMember :
      (value, identifier) ∈
        certificate.finalState.stringTable.entries := by
    simpa [certificate.stringTable] using member
  have extension :=
    functionComputation_preservesRelation (relation := StringRegistryExtension)
      context definition
      { stringTable := inputStringTable }
      (certificate.parameters, certificate.body)
      certificate.finalState certificate.computation
  rcases extension.covered (value, identifier) finalMember with
    inherited | generated
  · exact Or.inl inherited
  · right
    rw [certificate.stringGlobals]
    apply List.mem_map.mpr
    exact
      ⟨(value, identifier), List.mem_reverse.mpr generated, rfl⟩

end FunctionRegistryCertificate

/--
Registry coverage accumulated by lowering an ordered list of external items.
-/
structure ItemsRegistryCertificate
    (context : Context)
    (inputStringTable : StringTable)
    (lowered : LoweredTranslationUnit) : Prop where
  inputEntries :
    ∀ entry,
      entry ∈ inputStringTable.entries →
        entry ∈ lowered.stringTable.entries
  covered :
    ∀ value identifier,
      (value, identifier) ∈ lowered.stringTable.entries →
        (value, identifier) ∈ inputStringTable.entries ∨
          stringGlobal context identifier value ∈
            lowered.stringGlobals

/--
Ordered item lowering preserves inherited strings and accumulates an exact
global definition for every newly registered string.
-/
theorem lowerItems_registry
    (context : Context)
    (definedFunctions : List String)
    {items : List Surface.ExternalItem}
    {inputStringTable : StringTable}
    {lowered : LoweredTranslationUnit}
    (lowering :
      lowerItems context definedFunctions items inputStringTable =
        .ok lowered) :
    ItemsRegistryCertificate context inputStringTable lowered := by
  refine lowerItems_induction
    (motive := fun _ inputStringTable lowered =>
      ItemsRegistryCertificate context inputStringTable lowered)
    (fun _ => ⟨fun _ member => member, fun _ _ member => Or.inl member⟩) ?_ lowering
  intro _ _ _ _ _ _ _ tailCertificate step
  cases step with
  | skip => exact tailCertificate
  | declaration =>
      exact ⟨tailCertificate.inputEntries, tailCertificate.covered⟩
  | function _ functionLowering =>
      obtain ⟨functionCertificate⟩ := FunctionRegistryCertificate.ofLowering functionLowering
      constructor
      · intro entry member
        exact tailCertificate.inputEntries entry (functionCertificate.inputEntryMember member)
      · intro value identifier member
        rcases tailCertificate.covered value identifier member with intermediate | tailGlobal
        · rcases functionCertificate.entryCovered intermediate with inherited | functionGlobal
          · exact Or.inl inherited
          · exact Or.inr (List.mem_append.mpr (Or.inl functionGlobal))
        · exact Or.inr (List.mem_append.mpr (Or.inr tailGlobal))
  | global =>
      exact ⟨tailCertificate.inputEntries, tailCertificate.covered⟩

/--
An exact lowered-function occurrence together with preservation of its output
string table into the final table of the surrounding item sequence.
-/
def LoweredFunctionRegistryMember
    (context : Context)
    (definition : Surface.FunctionDefinition)
    (definitions : List (Clight.Ident × Clight.GlobDef))
    (finalStringTable : StringTable) : Prop :=
  ∃ identifier : Clight.Ident,
    ∃ inputStringTable : StringTable,
      ∃ loweredFunction : LoweredFunction,
        context.identifier definition.name = some identifier ∧
        lowerFunction context definition inputStringTable =
          .ok loweredFunction ∧
        (identifier,
          .function (.internal loweredFunction.function)) ∈ definitions ∧
        ∀ entry,
          entry ∈ loweredFunction.stringTable.entries →
            entry ∈ finalStringTable.entries

/--
Translation-unit lowering retains the exact selected function and
carries all of its output string entries into the unit's final registry.
-/
theorem lowerTranslationUnit_functionRegistry_mem
    {context : Context}
    {unit : Surface.TranslationUnit}
    {definition : Surface.FunctionDefinition}
    {lowered : LoweredTranslationUnit}
    (itemMember :
      .functionDefinition definition ∈ unit.items)
    (lowering :
      lowerTranslationUnit context unit = .ok lowered) :
    LoweredFunctionRegistryMember context definition
      lowered.definitions lowered.stringTable := by
  obtain ⟨loweredItems, _bodies, itemsLowering, -, -, rfl⟩ :=
    lowerTranslationUnit_eq_ok lowering
  obtain ⟨identifier, inputStringTable, loweredFunction, identifier_eq, function_eq, member,
      entries⟩ :=
    lowerItems_functionDefinition_mem context (definedFunctionNames unit.items)
      (fun output final => ∀ entry, entry ∈ output.entries → entry ∈ final.entries)
      (fun lowering => (lowerItems_registry context _ lowering).inputEntries)
      itemMember itemsLowering
  exact ⟨identifier, inputStringTable, loweredFunction, identifier_eq, function_eq,
    List.mem_append_right _ member, entries⟩

end CertiLean.EmitC.ToClight
