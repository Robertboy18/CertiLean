/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.ToClight.Stmt

/-!
# Lowering of function parameters

`addParameter` lowers a named Surface-C parameter into a local binding; its lemmas, and lemmas
such as `lowerParameters_result_types` and `lowerParameters_member_resolves_eq` for the whole
parameter list, show that parameter lowering preserves variables, earlier locals and identifier
agreement and returns the exact identifier-and-type pairs. `ToClight.lowerFunction`
(`ToClight.Function`) lowers the parameters of a function definition with them.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open CertiLean.EmitC

open CertiLean.CompCert.V318

/-- Lower a named Surface-C parameter: resolve its identifier and Clight type and add it as a local variable binding,
returning the identifier and type; an unnamed parameter is an error. -/
def addParameter (context : Context)
    (parameter : Surface.Parameter) :
    LowerM (Clight.Ident × Clight.CType) := do
  let some name := parameter.name
    | throw .unnamedParameter
  let identifier ← resolveIdentifier context name
  let type ← ofType context parameter.type
  addLocal {
    sourceName := name
    identifier := identifier
    type := type
    kind := .variable
  }
  pure (identifier, type)

/--
A successful lowering of the Surface-C parameter `parameter` names it `name`, resolves `name` to
`identifier` in `context`, translates its type to `type`, returns `(identifier, type)`, and its final
state is the state after adding the local binding of `name` to `identifier` and `type`.
-/
theorem addParameter_ok
    {context : Context}
    {parameter : Surface.Parameter}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState)) :
    ∃ name identifier type,
      parameter.name = some name ∧
        context.identifier name = some identifier ∧
        ofType context parameter.type = .ok type ∧
        result = (identifier, type) ∧
        (addLocal {
          sourceName := name
          identifier := identifier
          type := type
          kind := .variable
        }).run initialState = .ok ((), finalState) := by
  lowering_cases hlowering [addParameter, resolveIdentifier] with name identifier type unit
  obtain ⟨rfl, rfl⟩ := hlowering
  exact ⟨name, identifier, type, hname, hidentifier, htype, rfl, hunit⟩

/--
Adding a checked function parameter changes the local-binding stack but
preserves the exact automatic-variable list.
-/
theorem addParameter_preservesVariables
    (context : Context)
    (parameter : Surface.Parameter) :
    PreservesVariables (addParameter context parameter) := by
  intro initialState result finalState lowered
  obtain ⟨_, _, _, -, -, -, -, hadd⟩ := addParameter_ok lowered
  exact addLocal_preserves_variables hadd

/--
Successful lowering of a named Surface-C function parameter records the
exact local-stack transition and proves that the source name was fresh.
-/
theorem addParameter_success
    {context : Context}
    {parameter : Surface.Parameter}
    {name : String}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    (hname :
      parameter.name = some name)
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState)) :
    ∃ binding,
      binding.sourceName = name ∧
        findLocal? name initialState.locals = none ∧
        finalState.locals =
          binding :: initialState.locals := by
  obtain ⟨_, _, _, hname', -, -, -, hadd⟩ := addParameter_ok hlowering
  cases hname.symm.trans hname'
  exact ⟨_, rfl, addLocal_success hadd⟩

/--
Successful lowering of a named Surface-C parameter returns the identifier-and-type
pair fixed by the checked lowering context, and its state is the result of adding
the parameter's local binding.
-/
theorem addParameter_add
    {context : Context}
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    (hname :
      parameter.name = some name)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context parameter.type = .ok clightType)
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState)) :
    result = (identifier, clightType) ∧
      (addLocal {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      }).run initialState = .ok ((), finalState) := by
  obtain ⟨_, _, _, hname', hidentifier', htype', rfl, hadd⟩ := addParameter_ok hlowering
  cases hname.symm.trans hname'
  cases hidentifier.symm.trans hidentifier'
  cases htype.symm.trans htype'
  exact ⟨rfl, hadd⟩

/--
Successful lowering of a named Surface-C parameter resolves to the exact
binding determined by the immutable identifier context and checked type
translation.
-/
theorem addParameter_resolves_eq
    {context : Context}
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    (hname :
      parameter.name = some name)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context parameter.type = .ok clightType)
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState)) :
    findLocal? name finalState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
  exact addLocal_resolves
    (addParameter_add hname hidentifier htype hlowering).2

/--
Successful lowering of a named Surface-C parameter returns the exact
identifier-and-type pair fixed by the checked lowering context.
-/
theorem addParameter_result
    {context : Context}
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    (hname :
      parameter.name = some name)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context parameter.type = .ok clightType)
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState)) :
    result = (identifier, clightType) := by
  exact (addParameter_add hname hidentifier htype hlowering).1

/--
Adding a checked function parameter preserves agreement between every local
binding and the identifier allocated for its Surface-C source name.
-/
theorem addParameter_preservesSourceIdentifiers
    (context : Context)
    (parameter : Surface.Parameter) :
    PreservesSourceIdentifiers context
      (addParameter context parameter) := by
  intro initialState result finalState initialAgreement lowered
  obtain ⟨name, identifier, type, -, hidentifier, -, -, hadd⟩ := addParameter_ok lowered
  intro localName existing resolved
  rw [(addLocal_success hadd).2] at resolved
  by_cases namesEqual : name = localName
  · subst localName
    simp only [findLocal?, ↓reduceIte] at resolved
    cases resolved
    simpa using hidentifier
  · have headNameNe :
        ({ sourceName := name, identifier := identifier, type := type, kind := .variable } :
          LocalBinding).sourceName ≠ localName := namesEqual
    simp only [findLocal?, ite_eq_right headNameNe] at resolved
    exact initialAgreement resolved

/--
Successful lowering of a complete Surface-C parameter list preserves
source-name/identifier agreement.
-/
theorem lowerParameters_preservesSourceIdentifiers
    (context : Context)
    (parameters : List Surface.Parameter) :
    PreservesSourceIdentifiers context
      (parameters.mapM (addParameter context)) :=
  EmitC.Readiness.mapM_closed (m := LowerM)
    (property := fun computation => PreservesSourceIdentifiers context computation)
    (PreservesSourceIdentifiers.pure context) (fun head tail => head.bind tail)
    (addParameter_preservesSourceIdentifiers context) parameters

/--
Successful parameter lowering fixes the returned Clight type independently
of the concrete identifier selected for the parameter name.
-/
theorem addParameter_result_type
    {context : Context}
    {parameter : Surface.Parameter}
    {clightType : Clight.CType}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    (htype :
      ofType context parameter.type = .ok clightType)
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState)) :
    result.2 = clightType := by
  obtain ⟨_, _, _, -, -, htype', rfl, -⟩ := addParameter_ok hlowering
  cases htype.symm.trans htype'
  rfl

/--
Successful lowering of a complete parameter list preserves exactly the
independently translated parameter-type list.
-/
theorem lowerParameters_result_types
    {context : Context}
    {parameters : List Surface.Parameter}
    {clightTypes : List Clight.CType}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : State}
    (htypes :
      parameters.mapM (fun parameter =>
        ofType context parameter.type) =
          .ok clightTypes)
    (hlowering :
      (parameters.mapM (addParameter context)).run initialState =
        .ok (results, finalState)) :
    results.map Prod.snd = clightTypes :=
  EmitC.Readiness.mapM_run_ok_induction
    (motive := fun parameters _ results _ => ∀ clightTypes,
      parameters.mapM (fun parameter => ofType context parameter.type) = .ok clightTypes →
        results.map Prod.snd = clightTypes)
    (fun _ _ htypes => by
      simp only [List.mapM_nil, Pure.pure, Except.pure] at htypes
      injection htypes)
    (fun _ _ _ _ _ _ _ headLowering _ tailResultTypes _ htypes => by
      obtain ⟨clightType, clightTail, rfl, headType, tailTypes⟩ :=
        EmitC.Readiness.mapM_cons_ok htypes
      simp only [List.map_cons, addParameter_result_type headType headLowering,
        tailResultTypes clightTail tailTypes])
    hlowering clightTypes htypes

/--
Successful lowering of a singleton parameter list fixes its exact Clight
parameter-type list without requiring the caller to name the allocated atom.
-/
theorem lowerParameters_singleton_result_type
    {context : Context}
    {parameter : Surface.Parameter}
    {clightType : Clight.CType}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : State}
    (htype :
      ofType context parameter.type = .ok clightType)
    (hlowering :
      ([parameter].mapM (addParameter context)).run initialState =
        .ok (results, finalState)) :
    results.map Prod.snd = [clightType] :=
  lowerParameters_result_types
    (by simp only [List.mapM_cons, List.mapM_nil, htype] <;> rfl) hlowering

/--
Adding a successful named parameter preserves every older local lookup.
-/
theorem addParameter_preserves_local
    {context : Context}
    {parameter : Surface.Parameter}
    {parameterName name : String}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    {existing : LocalBinding}
    (hname :
      parameter.name = some parameterName)
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState))
    (resolved :
      findLocal? name initialState.locals = some existing) :
    findLocal? name finalState.locals = some existing := by
  obtain ⟨binding, sourceName, absent, finalLocals⟩ :=
    addParameter_success hname hlowering
  have names_ne : binding.sourceName ≠ name := by
    intro names_eq
    have name_eq : name = parameterName :=
      names_eq.symm.trans sourceName
    rw [name_eq] at resolved
    rw [absent] at resolved
    cases resolved
  rw [finalLocals]
  simp [findLocal?, names_ne, resolved]

/--
Every successful parameter insertion preserves older local lookups; successful
lowering itself supplies the parameter's required source name.
-/
theorem addParameter_preserves_existing_local
    {context : Context}
    {parameter : Surface.Parameter}
    {name : String}
    {result : Clight.Ident × Clight.CType}
    {initialState finalState : State}
    {existing : LocalBinding}
    (hlowering :
      (addParameter context parameter).run initialState =
        .ok (result, finalState))
    (resolved :
      findLocal? name initialState.locals = some existing) :
    findLocal? name finalState.locals = some existing := by
  cases hname : parameter.name with
  | none =>
      simp only [addParameter, hname] at hlowering
      change
        Except.error Error.unnamedParameter =
          Except.ok (result, finalState) at hlowering
      cases hlowering
  | some parameterName =>
      exact addParameter_preserves_local hname hlowering resolved

/--
Successful lowering of the complete Surface-C parameter list preserves every
lookup already present before parameter insertion.
-/
theorem lowerParameters_preserves_local
    {context : Context}
    {parameters : List Surface.Parameter}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : State}
    {name : String}
    {binding : LocalBinding}
    (hlowering :
      (parameters.mapM (addParameter context)).run initialState =
        .ok (results, finalState))
    (resolved :
      findLocal? name initialState.locals = some binding) :
    findLocal? name finalState.locals = some binding :=
  EmitC.Readiness.mapM_run_ok_induction
    (motive := fun _ (initialState : State) _ (finalState : State) =>
      findLocal? name initialState.locals = some binding →
        findLocal? name finalState.locals = some binding)
    (fun _ resolved => resolved)
    (fun _ _ _ _ _ _ _ head _ tail resolved =>
      tail (addParameter_preserves_existing_local head resolved))
    hlowering resolved

/--
Every member of a successfully lowered Surface-C parameter list is lowered from
some intermediate state, the rest of the parameter-lowering `mapM` runs from the
state it leaves to the final state, and its result is among the lowered results.
-/
theorem lowerParameters_member_split
    {context : Context}
    {parameters : List Surface.Parameter}
    {parameter : Surface.Parameter}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : State}
    (hlowering :
      (parameters.mapM (addParameter context)).run initialState =
        .ok (results, finalState))
    (member :
      parameter ∈ parameters) :
    ∃ (beforeState afterState : State)
      (result : Clight.Ident × Clight.CType)
      (rest : List Surface.Parameter)
      (restResults : List (Clight.Ident × Clight.CType)),
      (addParameter context parameter).run beforeState =
          .ok (result, afterState) ∧
        (rest.mapM (addParameter context)).run afterState =
          .ok (restResults, finalState) ∧
        result ∈ results :=
  EmitC.Readiness.mapM_run_ok_induction
    (motive := fun parameters _ results finalState => ∀ parameter, parameter ∈ parameters →
      ∃ (beforeState afterState : State)
        (result : Clight.Ident × Clight.CType)
        (rest : List Surface.Parameter)
        (restResults : List (Clight.Ident × Clight.CType)),
        (addParameter context parameter).run beforeState =
            .ok (result, afterState) ∧
          (rest.mapM (addParameter context)).run afterState =
            .ok (restResults, finalState) ∧
          result ∈ results)
    (fun _ _ member => by simp at member)
    (fun _ _ _ _ _ _ _ head tail inductionHypothesis _ member => by
      rcases List.mem_cons.1 member with rfl | member
      · exact ⟨_, _, _, _, _, head, tail, List.mem_cons.2 (Or.inl rfl)⟩
      · obtain ⟨beforeState, afterState, result, rest, restResults,
          hparameter, hrest, hresult⟩ := inductionHypothesis _ member
        exact ⟨beforeState, afterState, result, rest, restResults,
          hparameter, hrest, List.mem_cons.2 (Or.inr hresult)⟩)
    hlowering parameter member

/--
A named member of the exact Surface-C parameter list resolves after the
complete parameter-lowering `mapM` to the binding fixed by identifier and
type translation.
-/
theorem lowerParameters_member_resolves_eq
    {context : Context}
    {parameters : List Surface.Parameter}
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : State}
    (hlowering :
      (parameters.mapM (addParameter context)).run initialState =
        .ok (results, finalState))
    (member :
      parameter ∈ parameters)
    (hname :
      parameter.name = some name)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context parameter.type = .ok clightType) :
    findLocal? name finalState.locals =
      some {
        sourceName := name
        identifier := identifier
        type := clightType
        kind := .variable
      } := by
  obtain ⟨_, _, _, _, _, hparameter, hrest, _⟩ :=
    lowerParameters_member_split hlowering member
  exact lowerParameters_preserves_local hrest
    (addParameter_resolves_eq hname hidentifier htype hparameter)

/--
A named member of the Surface-C parameter list occurs as its exact checked
identifier-and-type pair in the result of parameter lowering.
-/
theorem lowerParameters_member_result
    {context : Context}
    {parameters : List Surface.Parameter}
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : State}
    (hlowering :
      (parameters.mapM (addParameter context)).run initialState =
        .ok (results, finalState))
    (member :
      parameter ∈ parameters)
    (hname :
      parameter.name = some name)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context parameter.type = .ok clightType) :
    (identifier, clightType) ∈ results := by
  obtain ⟨_, _, _, _, _, hparameter, _, hresult⟩ :=
    lowerParameters_member_split hlowering member
  rwa [addParameter_result hname hidentifier htype hparameter] at hresult

/--
Successful lowering of a singleton named parameter list returns exactly the
checked identifier-and-type pair fixed by the lowering context.
-/
theorem lowerParameters_singleton_result
    {context : Context}
    {parameter : Surface.Parameter}
    {name : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {results : List (Clight.Ident × Clight.CType)}
    {initialState finalState : State}
    (hname :
      parameter.name = some name)
    (hidentifier :
      context.identifier name = some identifier)
    (htype :
      ofType context parameter.type = .ok clightType)
    (hlowering :
      ([parameter].mapM (addParameter context)).run initialState =
        .ok (results, finalState)) :
    results = [(identifier, clightType)] := by
  have types := lowerParameters_singleton_result_type htype hlowering
  have member :=
    lowerParameters_member_result hlowering (List.mem_singleton_self parameter) hname hidentifier htype
  clear hlowering
  rcases results with _ | ⟨result, _ | ⟨_, _⟩⟩ <;> simp_all

end CertiLean.EmitC.ToClight
