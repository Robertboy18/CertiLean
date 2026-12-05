/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Stmt

/-!
# Lowering of function parameters

`addParameter` lowers a named Surface-C parameter into a local binding; its lemmas, and lemmas
such as `lowerParameters_result_types` and `lowerParameters_member_resolves_eq` for the whole
parameter list, show that parameter lowering preserves variables, earlier locals and identifier
agreement and returns the exact identifier-and-type pairs. `ToClight.lowerFunction`
(`ToClight.Function`) lowers the parameters of a function definition with them.
-/

namespace LeanCodegen.EmitC.ToClight

open LeanCodegen.EmitC

open LeanCodegen.CompCert.V318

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
Adding a checked function parameter changes the local-binding stack but
preserves the exact automatic-variable list.
-/
theorem addParameter_preservesVariables
    (context : Context)
    (parameter : Surface.Parameter) :
    PreservesVariables (addParameter context parameter) := by
  cases hname : parameter.name with
  | none =>
      simp [addParameter, hname]
      exact PreservesVariables.throw _
  | some name =>
      rw [addParameter]
      simp only [hname]
      exact (resolveIdentifier_preservesVariables context name).bind fun _ =>
        (PreservesVariables.lift
          (ofType context parameter.type)).bind fun type =>
            (show PreservesVariables
                (addLocal {
                  sourceName := name
                  identifier := _
                  type := type
                  kind := .variable
                }) from by
              intro initialState result finalState lowered
              exact addLocal_preserves_variables lowered).bind fun _ =>
                PreservesVariables.pure _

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
  simp only [addParameter, hname] at hlowering
  cases hidentifier :
      (resolveIdentifier context name).run initialState with
  | error error =>
      rw [StateT.run_bind, hidentifier] at hlowering
      cases hlowering
  | ok identifierResult =>
      obtain ⟨identifier, identifierState⟩ := identifierResult
      rw [StateT.run_bind, hidentifier] at hlowering
      change
        ((do
            let type ← ofType context parameter.type
            addLocal {
              sourceName := name
              identifier := identifier
              type := type
              kind := .variable
            }
            pure (identifier, type)) :
          LowerM (Clight.Ident × Clight.CType)).run identifierState =
            .ok (result, finalState) at hlowering
      rw [StateT.run_bind] at hlowering
      cases htype : ofType context parameter.type with
      | error error =>
          simp [liftM, MonadLiftT.monadLift,
            MonadLift.monadLift, htype,
            Bind.bind, Except.bind] at hlowering
      | ok type =>
          simp [liftM, MonadLiftT.monadLift,
            MonadLift.monadLift, htype,
            Bind.bind, Except.bind] at hlowering
          let binding : LocalBinding := {
            sourceName := name
            identifier := identifier
            type := type
            kind := .variable
          }
          change
            (do
              addLocal binding
              pure (identifier, type)).run identifierState =
                .ok (result, finalState) at hlowering
          rw [StateT.run_bind] at hlowering
          cases hadd :
              (addLocal binding).run identifierState with
          | error error =>
              rw [hadd] at hlowering
              cases hlowering
          | ok addResult =>
              obtain ⟨⟨⟩, addedState⟩ := addResult
              rw [hadd] at hlowering
              injection hlowering with output_eq
              have finalState_eq :
                  finalState = addedState := by
                simpa using
                  (congrArg Prod.snd output_eq).symm
              have identifierState_eq :
                  identifierState = initialState :=
                (resolveIdentifier_success hidentifier).2
              have insertion := addLocal_success hadd
              exact
                ⟨binding, rfl,
                  by
                    simpa [identifierState_eq] using insertion.1,
                  calc
                    finalState.locals = addedState.locals := by
                      rw [finalState_eq]
                    _ = binding :: identifierState.locals :=
                      insertion.2
                    _ = binding :: initialState.locals := by
                      rw [identifierState_eq]⟩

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
  let binding : LocalBinding := {
    sourceName := name
    identifier := identifier
    type := clightType
    kind := .variable
  }
  simp only [addParameter, hname] at hlowering
  simp [resolveIdentifier, hidentifier, htype,
    StateT.run_bind] at hlowering
  change
    ((fun pair => ((identifier, clightType), pair.2)) <$>
      (addLocal binding).run initialState) =
        .ok (result, finalState) at hlowering
  cases hadd : (addLocal binding).run initialState with
  | error error =>
      rw [hadd] at hlowering
      cases hlowering
  | ok pair =>
      obtain ⟨unitResult, addedState⟩ := pair
      cases unitResult
      rw [hadd] at hlowering
      injection hlowering with output_eq
      have finalState_eq :
          finalState = addedState := by
        simpa using (congrArg Prod.snd output_eq).symm
      subst finalState_eq
      exact ⟨(congrArg Prod.fst output_eq).symm, rfl⟩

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
  cases hname : parameter.name with
  | none =>
      simp only [addParameter, hname] at lowered
      change
        Except.error Error.unnamedParameter =
          Except.ok (result, finalState) at lowered
      cases lowered
  | some name =>
      cases hidentifier :
          (resolveIdentifier context name).run initialState with
      | error error =>
          simp only [addParameter, hname, StateT.run_bind,
            hidentifier] at lowered
          cases lowered
      | ok identifierResult =>
          obtain ⟨identifier, identifierState⟩ := identifierResult
          have identifierFacts :=
            resolveIdentifier_success hidentifier
          cases htype :
              ofType context parameter.type with
          | error error =>
              simp only [addParameter, hname, StateT.run_bind,
                hidentifier] at lowered
              change
                ((do
                    let type ← ofType context parameter.type
                    addLocal {
                      sourceName := name
                      identifier := identifier
                      type := type
                      kind := .variable
                    }
                    pure (identifier, type)) :
                  LowerM (Clight.Ident × Clight.CType)).run
                    identifierState =
                  .ok (result, finalState) at lowered
              rw [StateT.run_bind] at lowered
              simp [liftM, MonadLiftT.monadLift,
                MonadLift.monadLift, htype,
                Bind.bind, Except.bind] at lowered
          | ok clightType =>
              let bindingEq : LocalBinding := {
                sourceName := name
                identifier := identifier
                type := clightType
                kind := .variable
              }
              obtain
                  ⟨binding, sourceName, _, finalLocals⟩ :=
                addParameter_success hname lowered
              have resolution :=
                addParameter_resolves_eq hname identifierFacts.1
                  htype lowered
              have witnessResolution :
                  findLocal? name finalState.locals =
                    some binding := by
                rw [finalLocals]
                simp [findLocal?, sourceName]
              have binding_eq :
                  binding = bindingEq := by
                rw [witnessResolution] at resolution
                exact Option.some.inj <|
                  by simpa [bindingEq] using resolution
              subst binding
              intro localName existing resolved
              rw [finalLocals] at resolved
              by_cases namesEqual : name = localName
              · subst localName
                simp only [findLocal?, bindingEq, ↓reduceIte] at resolved
                cases resolved
                simpa [bindingEq] using identifierFacts.1
              · have headNameNe :
                    bindingEq.sourceName ≠ localName := by
                  simpa [bindingEq] using namesEqual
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
      (parameters.mapM (addParameter context)) := by
  induction parameters with
  | nil =>
      rw [List.mapM_nil]
      exact PreservesSourceIdentifiers.pure context _
  | cons parameter parameters inductionHypothesis =>
      rw [List.mapM_cons]
      exact
        (addParameter_preservesSourceIdentifiers context parameter).bind
          fun _ =>
            inductionHypothesis.bind fun _ =>
              PreservesSourceIdentifiers.pure context _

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
  cases hname : parameter.name with
  | none =>
      simp only [addParameter, hname] at hlowering
      change
        Except.error Error.unnamedParameter =
          Except.ok (result, finalState) at hlowering
      cases hlowering
  | some name =>
      cases hidentifier :
          (resolveIdentifier context name).run initialState with
      | error error =>
          simp only [addParameter, hname, StateT.run_bind,
            hidentifier] at hlowering
          cases hlowering
      | ok pair =>
          obtain ⟨identifier, identifierState⟩ := pair
          have identifier_eq :=
            (resolveIdentifier_success hidentifier).1
          exact congrArg Prod.snd <|
            addParameter_result hname identifier_eq htype
              hlowering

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
    results.map Prod.snd = [clightType] := by
  cases hhead :
      (addParameter context parameter).run initialState with
  | error error =>
      rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
      cases hlowering
  | ok pair =>
      obtain ⟨result, middleState⟩ := pair
      rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
      simp only [Bind.bind, Except.bind, List.mapM_nil,
        Pure.pure] at hlowering
      injection hlowering with results_eq
      have resultType :=
        addParameter_result_type htype hhead
      simpa [← resultType] using
        congrArg (fun output => output.1.map Prod.snd)
          results_eq.symm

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
    results.map Prod.snd = clightTypes := by
  induction parameters generalizing clightTypes results initialState
      finalState with
  | nil =>
      simp only [List.mapM_nil, Pure.pure, Except.pure] at htypes
      injection htypes with clightTypes_eq
      subst clightTypes
      simp only [List.mapM_nil, Pure.pure] at hlowering
      injection hlowering with results_eq
      simpa using congrArg (fun output => output.1) results_eq.symm
  | cons parameter parameters inductionHypothesis =>
      cases headType :
          ofType context parameter.type with
      | error error =>
          simp only [List.mapM_cons, headType, Bind.bind,
            Except.bind] at htypes
          cases htypes
      | ok clightType =>
          cases tailTypes :
              parameters.mapM (fun parameter =>
                ofType context parameter.type) with
          | error error =>
              simp only [List.mapM_cons, headType, tailTypes,
                Bind.bind, Except.bind]
                at htypes
              cases htypes
          | ok clightTail =>
              simp only [List.mapM_cons, headType, tailTypes,
                Bind.bind, Except.bind, Pure.pure, Except.pure]
                at htypes
              injection htypes with clightTypes_eq
              subst clightTypes
              cases headLowering :
                  (addParameter context parameter).run initialState with
              | error error =>
                  rw [List.mapM_cons, StateT.run_bind,
                    headLowering] at hlowering
                  cases hlowering
              | ok pair =>
                  obtain ⟨head, middleState⟩ := pair
                  cases tailLowering :
                      (parameters.mapM
                        (addParameter context)).run middleState with
                  | error error =>
                      rw [List.mapM_cons, StateT.run_bind,
                        headLowering] at hlowering
                      simp only [Bind.bind, Except.bind] at hlowering
                      unfold StateT.bind StateT.run at hlowering
                      change
                        parameters.mapM (addParameter context)
                            middleState =
                          .error error at tailLowering
                      simp only [tailLowering, Bind.bind,
                        Except.bind] at hlowering
                      cases hlowering
                  | ok tailPair =>
                      obtain ⟨tail, tailState⟩ := tailPair
                      rw [List.mapM_cons, StateT.run_bind,
                        headLowering] at hlowering
                      simp only [Bind.bind, Except.bind] at hlowering
                      unfold StateT.bind StateT.run at hlowering
                      change
                        parameters.mapM (addParameter context)
                            middleState =
                          .ok (tail, tailState) at tailLowering
                      simp only [tailLowering, Bind.bind,
                        Except.bind] at hlowering
                      change
                        Except.ok (head :: tail, tailState) =
                          Except.ok (results, finalState) at hlowering
                      injection hlowering with results_eq
                      have resultListEq :
                          head :: tail = results :=
                        congrArg Prod.fst results_eq
                      rw [← resultListEq]
                      have headResultType :
                          head.2 = clightType :=
                        addParameter_result_type headType headLowering
                      have tailResultTypes :
                          tail.map Prod.snd = clightTail :=
                        inductionHypothesis tailTypes tailLowering
                      simp only [List.map_cons, headResultType,
                        tailResultTypes]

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
    findLocal? name finalState.locals = some binding := by
  induction parameters generalizing
      results initialState finalState with
  | nil =>
      simp [List.mapM] at hlowering
      cases hlowering
      exact resolved
  | cons parameter parameters inductionHypothesis =>
      cases hhead :
          (addParameter context parameter).run initialState with
      | error error =>
          rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
          cases hlowering
      | ok headResult =>
          obtain ⟨head, middleState⟩ := headResult
          rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
          simp only [Bind.bind, Except.bind] at hlowering
          unfold StateT.bind StateT.run at hlowering
          dsimp at hlowering
          cases htail :
              (parameters.mapM (addParameter context)).run
                middleState with
          | error error =>
              change
                parameters.mapM (addParameter context) middleState =
                  Except.error error at htail
              rw [htail] at hlowering
              cases hlowering
          | ok tailResult =>
              obtain ⟨tail, tailState⟩ := tailResult
              change
                parameters.mapM (addParameter context) middleState =
                  Except.ok (tail, tailState) at htail
              rw [htail] at hlowering
              cases hlowering
              exact inductionHypothesis htail
                (addParameter_preserves_existing_local
                  hhead resolved)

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
        result ∈ results := by
  induction parameters generalizing
      results initialState finalState with
  | nil =>
      simp at member
  | cons headParameter parameters inductionHypothesis =>
      cases hhead :
          (addParameter context headParameter).run initialState with
      | error error =>
          rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
          cases hlowering
      | ok headResult =>
          obtain ⟨head, middleState⟩ := headResult
          rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
          simp only [Bind.bind, Except.bind] at hlowering
          unfold StateT.bind StateT.run at hlowering
          dsimp at hlowering
          cases htail :
              (parameters.mapM (addParameter context)).run
                middleState with
          | error error =>
              change
                parameters.mapM (addParameter context) middleState =
                  Except.error error at htail
              rw [htail] at hlowering
              cases hlowering
          | ok tailResult =>
              obtain ⟨tail, tailState⟩ := tailResult
              change
                parameters.mapM (addParameter context) middleState =
                  Except.ok (tail, tailState) at htail
              rw [htail] at hlowering
              cases hlowering
              simp only [List.mem_cons] at member
              rcases member with member | member
              · cases member
                exact ⟨_, _, _, _, _, hhead, htail,
                  List.mem_cons.2 (Or.inl rfl)⟩
              · obtain ⟨beforeState, afterState, result, rest, restResults,
                  hparameter, hrest, hresult⟩ := inductionHypothesis htail member
                exact ⟨beforeState, afterState, result, rest, restResults,
                  hparameter, hrest, List.mem_cons.2 (Or.inr hresult)⟩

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
  cases hhead :
      (addParameter context parameter).run initialState with
  | error error =>
      rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
      cases hlowering
  | ok pair =>
      obtain ⟨result, middleState⟩ := pair
      rw [List.mapM_cons, StateT.run_bind, hhead] at hlowering
      simp only [Bind.bind, Except.bind] at hlowering
      simp only [List.mapM_nil, Pure.pure] at hlowering
      injection hlowering with results_eq
      calc
        results = [result] :=
          (congrArg Prod.fst results_eq).symm
        _ = [(identifier, clightType)] := by
          rw [addParameter_result hname hidentifier htype hhead]

end LeanCodegen.EmitC.ToClight
