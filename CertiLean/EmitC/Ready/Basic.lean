/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EmitC.Types
import CertiLean.Impure.Fuel

/-!
# Emission readiness

The static predicates impure code must satisfy before the C emitter runs, beyond the
scope, arity, layout and reference-count assumptions of `DeclReady`. `TypeReady`,
`ScalarFieldReady` and `ClosedTermReady` place a type in the emitter's finite impure
type table, and `CodeTypesReady` and `DeclTypesReady` require this of every type the
function-body emitter reads. `CallArgumentsReady` and `TailArgumentsReady` fix the
erased and void representations of self-call arguments, with list lemmas, decision
procedures and the transfer to tail-call triples; `CodeSelfCallsReady` and
`DeclSelfCallsReady` require them at every full self-application. `ContextCoversScope`
and `ContextCoversGlobals` say the resolved `Direct.Context` supplies every local and
join the scope justifies and every global signature in the arity environment.

`Passes.ToImpureReadiness` checks the self-call condition on the output of `ToImpure`,
whose argument transformer cannot see the callee signature: `checkDeclaration` with its
soundness theorem and a `DeclarationCertificate`. Closing inversions carry
`CodeSelfCallsReady` to continuations, join bodies and selected case alternatives.
-/

/-!
### Static readiness for C emission

`DeclReady` records scope, arity, constructor-layout, and reference
count assumptions. C emission additionally requires every emitted binder type
to belong to the finite impure type table and every environment-dependent
lookup to be available in the resolved context. This module states those
additional obligations over the real syntax.
-/

namespace CertiLean.EmitC.Readiness

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- A type is emission-ready when it is the expression of some `Correspondence.SupportedType`, that is, it belongs to
the emitter's finite impure type table. -/
def TypeReady (type : Expr) : Prop :=
  ∃ supported : Correspondence.SupportedType,
    supported.expr = type

/-- A type is ready as a scalar field type when it is the expression of some `Correspondence.ScalarFieldType`, a type
accepted by the scalar projection and update helpers. -/
def ScalarFieldReady (type : Expr) : Prop :=
  ∃ supported : Correspondence.ScalarFieldType,
    supported.supported.expr = type

/-- Every parameter of the list has a type satisfying `TypeReady`. -/
def ParamsTypesReady (parameters : List (Param .impure)) : Prop :=
  Every (fun parameter => TypeReady parameter.type) parameters

/-- A signature is emission-ready when its result type and all its parameter types satisfy `TypeReady`. -/
def SignatureTypesReady (signature : Signature .impure) : Prop :=
  TypeReady signature.type ∧
    ParamsTypesReady signature.params.toList

/--
Pointwise representation readiness for the parameter and argument lists
retained by self-tail emission after void parameters are removed.

Captured variables may be converted by the generated C assignment. An erased
argument is emitted as `lean_box(0)`, so its retained destination is required
to be the impure erased slot represented by a Lean-object pointer.
-/
inductive TailArgumentsReady :
    List (Param .impure) → List (Arg .impure) → Prop where
  | nil :
      TailArgumentsReady [] []
  | fvar
      (parameter : Param .impure)
      (argumentId : FVarId)
      (tail : TailArgumentsReady parameters arguments) :
      TailArgumentsReady
        (parameter :: parameters) (.fvar argumentId :: arguments)
  | erased
      (parameter : Param .impure)
      (parameterType : parameter.type = ImpureType.erased)
      (tail : TailArgumentsReady parameters arguments) :
      TailArgumentsReady
        (parameter :: parameters) (.erased :: arguments)

/--
Representation readiness before self-tail emission removes void
parameters. At this boundary an erased argument may occupy either an erased
slot, which remains in generated C, or a void slot, which the emitter removes.
-/
inductive CallArgumentsReady :
    List (Param .impure) → List (Arg .impure) → Prop where
  | nil :
      CallArgumentsReady [] []
  | fvar
      (parameter : Param .impure)
      (argumentId : FVarId)
      (tail : CallArgumentsReady parameters arguments) :
      CallArgumentsReady
        (parameter :: parameters) (.fvar argumentId :: arguments)
  | erased
      (parameter : Param .impure)
      (parameterType :
        parameter.type = ImpureType.erased ∨
          parameter.type = ImpureType.void)
      (tail : CallArgumentsReady parameters arguments) :
      CallArgumentsReady
        (parameter :: parameters) (.erased :: arguments)

/--
Inverting an erased unfiltered head recovers the two exact impure
representations accepted before void filtering.
-/
theorem CallArgumentsReady.erasedHeadType
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (ready :
      CallArgumentsReady
        (parameter :: parameters) (.erased :: arguments)) :
    parameter.type = ImpureType.erased ∨
      parameter.type = ImpureType.void := by
  cases ready with
  | erased _ parameterType _ => exact parameterType

/-- Removing one unfiltered erased head preserves readiness of the tail. -/
theorem CallArgumentsReady.erasedTail
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (ready :
      CallArgumentsReady
        (parameter :: parameters) (.erased :: arguments)) :
    CallArgumentsReady parameters arguments := by
  cases ready with
  | erased _ _ tail => exact tail

/-- Removing one unfiltered captured-variable head preserves readiness. -/
theorem CallArgumentsReady.fvarTail
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {argumentId : FVarId}
    {arguments : List (Arg .impure)}
    (ready :
      CallArgumentsReady
        (parameter :: parameters) (.fvar argumentId :: arguments)) :
    CallArgumentsReady parameters arguments := by
  cases ready with
  | fvar _ _ tail => exact tail

/--
Every full application of the current function in one impure let value agrees
with the current declaration's complete parameter list. Other let-value
constructors impose no self-call obligation.
-/
def LetValueSelfCallReady
    (currentFunction : Name)
    (currentParameters : List (Param .impure)) :
    LetValue .impure → Prop
  | .fap functionName arguments =>
      functionName = currentFunction →
        CallArgumentsReady currentParameters arguments.toList
  | _ =>
      True

/-- Recover call readiness from an exact full self-application. -/
theorem LetValueSelfCallReady.ofFap
    {currentFunction : Name}
    {currentParameters : List (Param .impure)}
    {value : LetValue .impure}
    {arguments : Array (Arg .impure)}
    (ready :
      LetValueSelfCallReady currentFunction currentParameters value)
    (value_eq :
      value = .fap currentFunction arguments) :
    CallArgumentsReady currentParameters arguments.toList := by
  rw [value_eq] at ready
  exact ready rfl

mutual

  /--
  Every full self-application in an impure declaration body has arguments
  ready for that declaration's complete parameter list. This covers nested
  join bodies, alternatives, and all continuation-bearing impure operations.
  -/
  inductive CodeSelfCallsReady
      (currentFunction : Name)
      (currentParameters : List (Param .impure)) :
      Code .impure → Prop where
    | letDecl
        (hvalue :
          LetValueSelfCallReady
            currentFunction currentParameters declaration.value)
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.let declaration next)
    | joinPoint
        (hbody :
          CodeSelfCallsReady
            currentFunction currentParameters declaration.value)
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.jp declaration next)
    | jump :
        CodeSelfCallsReady currentFunction currentParameters
          (.jmp fvarId arguments)
    | cases
        (halternatives :
          ∀ alternative ∈ cases.alts.toList,
            AltSelfCallsReady
              currentFunction currentParameters alternative) :
        CodeSelfCallsReady currentFunction currentParameters
          (.cases cases)
    | return :
        CodeSelfCallsReady currentFunction currentParameters
          (.return fvarId)
    | unreachable :
        CodeSelfCallsReady currentFunction currentParameters
          (.unreach type)
    | objectSet
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.oset objectId index value next)
    | usizeSet
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.uset objectId index valueId next)
    | scalarSet
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.setTag objectId tag next)
    | increment
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.inc fvarId count check persistent next)
    | decrement
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.dec fvarId count check persistent objects next)
    | delete
        (hnext :
          CodeSelfCallsReady currentFunction currentParameters next) :
        CodeSelfCallsReady currentFunction currentParameters
          (.del fvarId next)

  inductive AltSelfCallsReady
      (currentFunction : Name)
      (currentParameters : List (Param .impure)) :
      Alt .impure → Prop where
    | constructor
        (hcode :
          CodeSelfCallsReady currentFunction currentParameters code) :
        AltSelfCallsReady currentFunction currentParameters
          (.ctorAlt info code)
    | default
        (hcode :
          CodeSelfCallsReady currentFunction currentParameters code) :
        AltSelfCallsReady currentFunction currentParameters
          (.default code)

end

/-- Invert the leading let node of whole-body self-call readiness. -/
theorem CodeSelfCallsReady.letValue
    {currentFunction : Name}
    {currentParameters : List (Param .impure)}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    (ready :
      CodeSelfCallsReady currentFunction currentParameters
        (.let declaration next)) :
    LetValueSelfCallReady
      currentFunction currentParameters declaration.value := by
  cases ready with
  | letDecl hvalue _ => exact hvalue

/--
Self-call readiness for a complete impure declaration, using the exact name
and parameter array stored in its signature.
-/
def DeclSelfCallsReady (declaration : Decl .impure) : Prop :=
  match declaration.value with
  | .code code =>
      CodeSelfCallsReady declaration.name
        declaration.params.toList code
  | .extern _ =>
      True

/--
The exact void filter used by `emitTailCall` turns readiness of
the original call lists into readiness of the retained generated-C lists.
-/
theorem CallArgumentsReady.filterVoid
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (ready : CallArgumentsReady parameters arguments) :
    let pairs :=
      (parameters.zip arguments).filter
        fun (parameter, _) => !parameter.type.isVoid
    TailArgumentsReady
      (pairs.map Prod.fst) (pairs.map Prod.snd) := by
  induction ready with
  | nil =>
      exact TailArgumentsReady.nil
  | fvar parameter argumentId tail inductionHypothesis =>
      cases parameterVoid : parameter.type.isVoid with
      | false =>
        simpa [parameterVoid] using
          TailArgumentsReady.fvar
            parameter argumentId inductionHypothesis
      | true =>
        simpa [parameterVoid] using inductionHypothesis
  | erased parameter parameterType tail inductionHypothesis =>
      rcases parameterType with parameterErased | parameterVoid
      · have parameterNotVoid :
            parameter.type.isVoid = false := by
          rw [parameterErased]
          rfl
        simpa [parameterNotVoid] using
          TailArgumentsReady.erased
            parameter parameterErased inductionHypothesis
      · have parameterIsVoid :
            parameter.type.isVoid = true := by
          rw [parameterVoid]
          rfl
        simpa [parameterIsVoid] using inductionHypothesis

/--
Representation readiness for one exact triple consumed by the
self-tail assignment and buffered-declaration passes.
-/
def TailCallTripleReady :
    ConstructorCorrespondence.TailCallTriple → Prop
  | ((parameter, .erased), _) =>
      parameter.type = ImpureType.erased
  | ((_, .fvar _), _) =>
      True

/-- Every triple of the list satisfies `TailCallTripleReady`. -/
def TailCallTriplesReady
    (triples : List ConstructorCorrespondence.TailCallTriple) : Prop :=
  Every TailCallTripleReady triples

/-- Removing the first exact emitted triple preserves list readiness. -/
theorem TailCallTriplesReady.tail
    {triple : ConstructorCorrespondence.TailCallTriple}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    (ready : TailCallTriplesReady (triple :: triples)) :
    TailCallTriplesReady triples :=
  ready.2

/--
Induction over a successful monadic map: a relation between the inputs and the outputs that holds for the empty lists
and extends by one input and the output emitted for it holds for every successful `mapM`.
-/
theorem mapM_ok_induction
    {ε α β : Type _}
    {function : α → Except ε β}
    {motive : List α → List β → Prop}
    (nil : motive [] [])
    (cons : ∀ input output inputs outputs, function input = .ok output →
      motive inputs outputs → motive (input :: inputs) (output :: outputs)) :
    ∀ {inputs : List α} {outputs : List β},
      inputs.mapM function = .ok outputs → motive inputs outputs
  | [], outputs, emitted => by
      simp only [List.mapM_nil, pure, Except.pure] at emitted
      injection emitted with outputs_eq
      subst outputs
      exact nil
  | input :: inputs, outputs, emitted => by
      cases headEmission : function input with
      | error error =>
          simp only [List.mapM_cons, headEmission, Bind.bind,
            Except.bind] at emitted
          cases emitted
      | ok output =>
          cases tailEmission : inputs.mapM function with
          | error error =>
              simp only [List.mapM_cons, headEmission, tailEmission,
                Bind.bind, Except.bind] at emitted
              cases emitted
          | ok tailOutputs =>
              simp only [List.mapM_cons, headEmission, tailEmission,
                Bind.bind, Except.bind, pure, Except.pure] at emitted
              injection emitted with outputs_eq
              subst outputs
              exact cons input output inputs tailOutputs headEmission
                (mapM_ok_induction nil cons tailEmission)

/--
Induction over a successful monadic filter-map: a relation between the inputs and the retained outputs that holds for
the empty lists, survives an input the function drops and extends by one input and the output retained for it holds
for every successful `filterMapM`.
-/
theorem filterMapM_ok_induction
    {ε α β : Type _}
    {function : α → Except ε (Option β)}
    {motive : List α → List β → Prop}
    (nil : motive [] [])
    (none : ∀ input inputs outputs, function input = .ok none →
      motive inputs outputs → motive (input :: inputs) outputs)
    (some : ∀ input output inputs outputs, function input = .ok (some output) →
      motive inputs outputs → motive (input :: inputs) (output :: outputs)) :
    ∀ {inputs : List α} {outputs : List β},
      inputs.filterMapM function = .ok outputs → motive inputs outputs
  | [], outputs, emitted => by
      simp only [List.filterMapM_nil] at emitted
      injection emitted with outputs_eq
      subst outputs
      exact nil
  | input :: inputs, outputs, emitted => by
      cases headEmission : function input with
      | error error =>
          simp only [List.filterMapM_cons, headEmission] at emitted
          cases emitted
      | ok optionalOutput =>
          cases optionalOutput with
          | none =>
              have tailEmission :
                  inputs.filterMapM function = .ok outputs := by
                simpa only [List.filterMapM_cons, headEmission,
                  Bind.bind, Except.bind, Pure.pure,
                  Except.pure] using emitted
              exact none input inputs outputs headEmission
                (filterMapM_ok_induction nil none some tailEmission)
          | some output =>
              cases tailEmission : inputs.filterMapM function with
              | error error =>
                  simp only [List.filterMapM_cons, headEmission,
                    tailEmission] at emitted
                  cases emitted
              | ok tailOutputs =>
                  simp only [List.filterMapM_cons, headEmission,
                    tailEmission] at emitted
                  injection emitted with outputs_eq
                  subst outputs
                  exact some input output inputs tailOutputs headEmission
                    (filterMapM_ok_induction nil none some tailEmission)

/--
Successful monadic mapping preserves list length. This small structural lemma
is used to align emitted Surface C arguments with their retained IR arguments.
-/
theorem mapM_ok_length
    {ε α β : Type}
    {function : α → Except ε β} :
    ∀ {inputs : List α} {outputs : List β},
      inputs.mapM function = .ok outputs →
        outputs.length = inputs.length := by
  intro inputs outputs emitted
  exact mapM_ok_induction (function := function)
    (motive := fun inputs outputs => outputs.length = inputs.length) rfl
    (fun _ _ _ _ _ (length_eq : List.length _ = List.length _) => by simp [length_eq]) emitted

/--
Zipping ready retained arguments with the equally long emitted expression list
produces readiness for the exact triples traversed by `emitTailCall`.
-/
theorem TailArgumentsReady.toTailCallTriples
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    (ready : TailArgumentsReady parameters arguments) :
    ∀ {surfaceArguments : List Surface.Expr},
      surfaceArguments.length = arguments.length →
        TailCallTriplesReady
          ((parameters.zip arguments).zip surfaceArguments) := by
  induction ready with
  | nil =>
      intro surfaceArguments surfaceLength
      cases surfaceArguments with
      | nil =>
          exact True.intro
      | cons _ _ =>
          simp at surfaceLength
  | fvar parameter argumentId tail inductionHypothesis =>
      intro surfaceArguments surfaceLength
      cases surfaceArguments with
      | nil =>
          simp at surfaceLength
      | cons surfaceArgument remainingSurfaceArguments =>
          exact
            ⟨True.intro,
              inductionHypothesis (by simpa using surfaceLength)⟩
  | erased parameter parameterType tail inductionHypothesis =>
      intro surfaceArguments surfaceLength
      cases surfaceArguments with
      | nil =>
          simp at surfaceLength
      | cons surfaceArgument remainingSurfaceArguments =>
          exact
            ⟨parameterType,
              inductionHypothesis (by simpa using surfaceLength)⟩

/--
Structural recognition of the exact impure erased type. This deliberately
does not use general `Expr` equality: erased slots are the
zero-argument `lcErased` constant.
-/
def Erased : Expr → Prop
  | .const name levels =>
      name = ``lcErased ∧ levels = []
  | _ =>
      False

/-- `Erased type` is decidable. -/
instance erasedDecidable (type : Expr) :
    Decidable (Erased type) := by
  cases type <;> simp only [Erased] <;> infer_instance

/-- Structural erased recognition yields the type equation. -/
theorem Erased.eq
    {type : Expr}
    (recognized : Erased type) :
    type = ImpureType.erased := by
  cases type <;> simp_all [Erased, ImpureType.erased]

/--
Structural recognition of the exact impure void type removed by
self-tail emission.
-/
def Void : Expr → Prop
  | .const name levels =>
      name = ``lcVoid ∧ levels = []
  | _ =>
      False

/-- `Void type` is decidable. -/
instance voidDecidable (type : Expr) :
    Decidable (Void type) := by
  cases type <;> simp only [Void] <;> infer_instance

/-- Structural void recognition yields the type equation. -/
theorem Void.eq
    {type : Expr}
    (recognized : Void type) :
    type = ImpureType.void := by
  cases type <;> simp_all [Void, ImpureType.void]

/--
The pre-filter call representation invariant is executable. In particular,
an erased argument is accepted only for the exact erased or void constants.
-/
instance callArgumentsReadyDecidable :
    ∀ (parameters : List (Param .impure))
      (arguments : List (Arg .impure)),
      Decidable (CallArgumentsReady parameters arguments)
  | [], [] =>
      isTrue .nil
  | [], _ :: _ =>
      isFalse fun ready => by cases ready
  | _ :: _, [] =>
      isFalse fun ready => by cases ready
  | parameter :: parameters, .fvar argumentId :: arguments =>
      match callArgumentsReadyDecidable parameters arguments with
      | isTrue tail =>
          isTrue (.fvar parameter argumentId tail)
      | isFalse tailNotReady =>
          isFalse fun ready =>
            tailNotReady ready.fvarTail
  | parameter :: parameters, .erased :: arguments =>
      if erased : Erased parameter.type then
        match callArgumentsReadyDecidable parameters arguments with
        | isTrue tail =>
            isTrue (.erased parameter (.inl erased.eq) tail)
        | isFalse tailNotReady =>
            isFalse fun ready =>
              tailNotReady ready.erasedTail
      else if void : Void parameter.type then
        match callArgumentsReadyDecidable parameters arguments with
        | isTrue tail =>
            isTrue (.erased parameter (.inr void.eq) tail)
        | isFalse tailNotReady =>
            isFalse fun ready =>
              tailNotReady ready.erasedTail
      else
        isFalse fun ready => by
          rcases ready.erasedHeadType with parameterErased | parameterVoid
          · exact erased (by
              rw [parameterErased]
              exact ⟨rfl, rfl⟩)
          · exact void (by
              rw [parameterVoid]
              exact ⟨rfl, rfl⟩)

/-- Type readiness of one let declaration: its type satisfies `TypeReady`, a scalar projection's type also satisfies
`ScalarFieldReady`, and the type recorded in a `box` value satisfies `TypeReady`. -/
def LetTypesReady (declaration : LetDecl .impure) : Prop :=
  TypeReady declaration.type ∧
    match declaration.value with
    | .sproj .. =>
        ScalarFieldReady declaration.type
    | .box type .. =>
        TypeReady type
    | _ =>
        True

mutual

  /--
  Every type read by the function-body portion of `EmitC` belongs
  to its finite impure type table.
  -/
  inductive CodeTypesReady : Code .impure → Prop where
    | letDecl
        (hdeclaration : LetTypesReady declaration)
        (hnext : CodeTypesReady next) :
        CodeTypesReady (.let declaration next)
    | joinPoint
        (hparameters : ParamsTypesReady declaration.params.toList)
        (hbody : CodeTypesReady declaration.value)
        (hnext : CodeTypesReady next) :
        CodeTypesReady (.jp declaration next)
    | jump :
        CodeTypesReady (.jmp fvarId arguments)
    | cases
        (halternatives :
          ∀ alternative ∈ cases.alts.toList,
            AltTypesReady alternative) :
        CodeTypesReady (.cases cases)
    | return :
        CodeTypesReady (.return fvarId)
    | unreachable :
        CodeTypesReady (.unreach type)
    | objectSet
        (hnext : CodeTypesReady next) :
        CodeTypesReady (.oset objectId index value next)
    | usizeSet
        (hnext : CodeTypesReady next) :
        CodeTypesReady (.uset objectId index valueId next)
    | scalarSet
        (htype : ScalarFieldReady type)
        (hnext : CodeTypesReady next) :
        CodeTypesReady
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (hnext : CodeTypesReady next) :
        CodeTypesReady (.setTag objectId tag next)
    | increment
        (hnext : CodeTypesReady next) :
        CodeTypesReady
          (.inc fvarId count check persistent next)
    | decrement
        (hnext : CodeTypesReady next) :
        CodeTypesReady
          (.dec fvarId count check persistent objects next)
    | delete
        (hnext : CodeTypesReady next) :
        CodeTypesReady (.del fvarId next)

  inductive AltTypesReady : Alt .impure → Prop where
    | constructor
        (hcode : CodeTypesReady code) :
        AltTypesReady (.ctorAlt info code)
    | default
        (hcode : CodeTypesReady code) :
        AltTypesReady (.default code)

end

/-- Type readiness of a declaration value: `CodeTypesReady` for a code body, and no condition for an `extern` value. -/
def DeclValueTypesReady : DeclValue .impure → Prop
  | .code code => CodeTypesReady code
  | .extern _ => True

/-- A declaration is type-ready for emission: its result type and parameter types satisfy `TypeReady`, and its value
satisfies `DeclValueTypesReady`. -/
structure DeclTypesReady (declaration : Decl .impure) : Prop where
  result : TypeReady declaration.type
  parameters : ParamsTypesReady declaration.params.toList
  value : DeclValueTypesReady declaration.value

/--
The resolved local context contains every local and join lookup justified by
the lexical scope used by `CodeReady`.
-/
structure ContextCoversScope
    (context : Direct.Context) (scope : Scope) : Prop where
  localVariable :
    ∀ fvarId, scope.variables fvarId →
      ∃ name type,
        context.localName fvarId = some name ∧
        context.localType fvarId = some type ∧
        TypeReady type
  join :
    ∀ fvarId arity, scope.joins fvarId arity →
      ∃ declaration,
        context.joinInfo fvarId = some declaration ∧
        declaration.params.size = arity ∧
        ParamsTypesReady declaration.params.toList

/--
The resolved function table contains every global signature justified by the
arity environment used by `DeclReady`.
-/
structure ContextCoversGlobals
    (context : Direct.Context) (globals : GlobalInfo) : Prop where
  function :
    ∀ name arity, globals.functionArity name = some arity →
      ∃ information,
        context.functionInfo name = some information ∧
        information.signature.name = name ∧
        information.signature.params.size = arity ∧
        SignatureTypesReady information.signature

/-- If `context` covers `globals` and `globals.functionArity name = some arity`, then
`Direct.requireFunction context name` succeeds with information whose signature has `arity` parameters and satisfies
`SignatureTypesReady`. -/
theorem ContextCoversGlobals.requireFunction_exists
    {context : Direct.Context}
    {globals : GlobalInfo}
    (covers : ContextCoversGlobals context globals)
    {name : Name}
    {arity : Nat}
    (hglobal : globals.functionArity name = some arity) :
    ∃ information,
      Direct.requireFunction context name = .ok information ∧
      information.signature.params.size = arity ∧
      SignatureTypesReady information.signature := by
  rcases covers.function name arity hglobal with
    ⟨information, hlookup, hname, harity, htypes⟩
  refine ⟨information, ?_, harity, htypes⟩
  simp [Direct.requireFunction, hlookup, hname]
  rfl

/-- Every compiler context covers the empty global information. -/
theorem ContextCoversGlobals.empty (context : Direct.Context) :
    ContextCoversGlobals context GlobalInfo.empty where
  function _ _ found := by simp [GlobalInfo.empty] at found

/-- Every compiler context covers `GlobalInfo.ofConstructorTags tags`, whatever `tags` is. -/
theorem ContextCoversGlobals.ofConstructorTags (context : Direct.Context)
    (tags : Name → List Nat) :
    ContextCoversGlobals context (GlobalInfo.ofConstructorTags tags) where
  function _ _ found := by simp [GlobalInfo.ofConstructorTags] at found

/-- Check `predicate` on each element of a list by `checkOne`, in order: the certificate of
`Every predicate values`, or the first error. The declaration-list checkers of the readiness
files are this function applied to their one-declaration checker. -/
def checkEvery {ε : Type} {predicate : α → Prop}
    (checkOne : (value : α) → Except ε (PLift (predicate value))) :
    (values : List α) → Except ε (PLift (Every predicate values))
  | [] => .ok ⟨trivial⟩
  | value :: values => do
      let ⟨head⟩ ← checkOne value
      let ⟨tail⟩ ← checkEvery checkOne values
      return ⟨head, tail⟩

/--
A compiler context covers global information whose only function is `target`, of arity `arity`
(`functionArity`), when its function table maps `target` to `information`, a ready signature
named `target` with `arity` parameters.
-/
theorem ContextCoversGlobals.ofSingleFunction {context : Direct.Context} {globals : GlobalInfo}
    {target : Name} {arity : Nat}
    (functionArity :
      ∀ name, globals.functionArity name = if name = target then some arity else none)
    (information : Direct.FunctionInfo)
    (found : context.functionInfo target = some information)
    (name_eq : information.signature.name = target)
    (size_eq : information.signature.params.size = arity)
    (typesReady : SignatureTypesReady information.signature) :
    ContextCoversGlobals context globals where
  function name foundArity global := by
    rw [functionArity] at global
    by_cases isTarget : name = target
    · simp [isTarget] at global
      subst isTarget global
      exact ⟨information, found, name_eq, size_eq, typesReady⟩
    · simp [isTarget] at global

end CertiLean.EmitC.Readiness

/-!
### Validation of `ToImpure` self-call representations

The pinned `ToImpure` argument transformer converts normalized source erased
and type arguments to the single impure erased constructor. The argument
transformer does not receive the callee signature, so the exact erased/void
destination fact needed by C emission is checked over the complete
impure declaration.

This module defines an executable structural check and proves that every
successful result constructs `EmitC.Readiness.DeclSelfCallsReady`.
-/

namespace CertiLean.Passes.ToImpureReadiness

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- Check one impure let value against the current declaration signature. -/
def checkLetValue
    (currentFunction : Name)
    (currentParameters : List (Param .impure)) :
    LetValue .impure → Bool
  | .fap functionName arguments =>
      if functionName = currentFunction then
        decide
          (Readiness.CallArgumentsReady
            currentParameters arguments.toList)
      else
        true
  | _ =>
      true

mutual

  /--
  Fuel-bounded validation of every full self-call in actual impure LCNF code.
  Recursive calls always consume fuel; terminal constructors succeed
  immediately.
  -/
  def checkCode :
      Nat → Name → List (Param .impure) → Code .impure → Bool
    | 0, _, _, _ =>
        false
    | fuel + 1, currentFunction, currentParameters,
        .let declaration next =>
        checkLetValue currentFunction currentParameters declaration.value &&
          checkCode fuel currentFunction currentParameters next
    | _ + 1, _, _,
        .fun _ _ purity =>
        nomatch purity
    | fuel + 1, currentFunction, currentParameters,
        .jp declaration next =>
        checkCode fuel currentFunction currentParameters declaration.value &&
          checkCode fuel currentFunction currentParameters next
    | _ + 1, _, _, .jmp _ _ =>
        true
    | fuel + 1, currentFunction, currentParameters,
        .cases cases =>
        cases.alts.toList.all fun alternative =>
          checkAlt fuel currentFunction currentParameters alternative
    | _ + 1, _, _, .return _ =>
        true
    | _ + 1, _, _, .unreach _ =>
        true
    | fuel + 1, currentFunction, currentParameters,
        .oset _ _ _ next =>
        checkCode fuel currentFunction currentParameters next
    | fuel + 1, currentFunction, currentParameters,
        .uset _ _ _ next =>
        checkCode fuel currentFunction currentParameters next
    | fuel + 1, currentFunction, currentParameters,
        .sset _ _ _ _ _ next =>
        checkCode fuel currentFunction currentParameters next
    | fuel + 1, currentFunction, currentParameters,
        .setTag _ _ next =>
        checkCode fuel currentFunction currentParameters next
    | fuel + 1, currentFunction, currentParameters,
        .inc _ _ _ _ next =>
        checkCode fuel currentFunction currentParameters next
    | fuel + 1, currentFunction, currentParameters,
        .dec _ _ _ _ _ next =>
        checkCode fuel currentFunction currentParameters next
    | fuel + 1, currentFunction, currentParameters,
        .del _ next =>
        checkCode fuel currentFunction currentParameters next

  /-- Fuel-bounded validation of one actual impure case alternative. -/
  def checkAlt :
      Nat → Name → List (Param .impure) → Alt .impure → Bool
    | 0, _, _, _ =>
        false
    | _ + 1, _, _,
        .alt _ _ _ purity =>
        nomatch purity
    | fuel + 1, currentFunction, currentParameters,
        .ctorAlt _ code =>
        checkCode fuel currentFunction currentParameters code
    | fuel + 1, currentFunction, currentParameters,
        .default code =>
        checkCode fuel currentFunction currentParameters code

end

/--
Use the structural node count `codeFuel` as the traversal budget for a
complete impure declaration body.
-/
def checkDeclaration (declaration : Decl .impure) : Bool :=
  match declaration.value with
  | .code code =>
      checkCode (codeFuel code + 1) declaration.name
        declaration.params.toList code
  | .extern _ =>
      true

/-- A true list-wide Boolean check holds at each member. -/
private theorem listAll_of_mem
    {α : Type}
    {predicate : α → Bool}
    {values : List α}
    (all : values.all predicate = true)
    {value : α}
    (member : value ∈ values) :
    predicate value = true := by
  induction values with
  | nil =>
      contradiction
  | cons head tail inductionHypothesis =>
      simp only [List.all_cons, Bool.and_eq_true] at all
      simp only [List.mem_cons] at member
      rcases member with member | member
      · simpa [member] using all.1
      · exact inductionHypothesis all.2 member

/-- Soundness of the executable let-value check. -/
theorem checkLetValue_sound
    {currentFunction : Name}
    {currentParameters : List (Param .impure)}
    {value : LetValue .impure}
    (checked :
      checkLetValue currentFunction currentParameters value = true) :
    Readiness.LetValueSelfCallReady
      currentFunction currentParameters value := by
  cases value with
  | lit literal =>
      trivial
  | erased =>
      trivial
  | proj _ _ _ purity =>
      cases purity
  | const _ _ _ purity =>
      cases purity
  | fvar _ _ =>
      trivial
  | ctor _ _ _ =>
      trivial
  | oproj _ _ _ =>
      trivial
  | uproj _ _ _ =>
      trivial
  | sproj _ _ _ _ =>
      trivial
  | fap functionName arguments _ =>
      by_cases same : functionName = currentFunction
      · subst functionName
        intro _
        apply of_decide_eq_true
        simpa [checkLetValue] using checked
      · intro equality
        exact False.elim (same equality)
  | pap _ _ _ =>
      trivial
  | reset _ _ _ =>
      trivial
  | reuse _ _ _ _ _ =>
      trivial
  | box _ _ _ =>
      trivial
  | unbox _ _ =>
      trivial
  | isShared _ _ =>
      trivial

/--
Soundness for both mutually recursive validators at a common fuel value.
-/
theorem checkCodeAndAlt_sound
    (currentFunction : Name)
    (currentParameters : List (Param .impure)) :
    ∀ fuel,
      (∀ code,
        checkCode fuel currentFunction currentParameters code = true →
          Readiness.CodeSelfCallsReady
            currentFunction currentParameters code) ∧
      (∀ alternative,
        checkAlt fuel currentFunction currentParameters alternative = true →
          Readiness.AltSelfCallsReady
            currentFunction currentParameters alternative) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro code checked
        simp [checkCode] at checked
      · intro alternative checked
        simp [checkAlt] at checked
  | succ fuel inductionHypothesis =>
      constructor
      · intro code checked
        cases code with
        | «let» declaration next =>
            simp only [checkCode, Bool.and_eq_true] at checked
            exact
              .letDecl
                (checkLetValue_sound checked.1)
                (inductionHypothesis.1 next checked.2)
        | «fun» declaration next purity =>
            cases purity
        | jp declaration next =>
            simp only [checkCode, Bool.and_eq_true] at checked
            exact
              .joinPoint
                (inductionHypothesis.1 declaration.value checked.1)
                (inductionHypothesis.1 next checked.2)
        | jmp fvarId arguments =>
            exact .jump
        | cases cases =>
            apply Readiness.CodeSelfCallsReady.cases
            intro alternative member
            exact
              inductionHypothesis.2 alternative <|
                listAll_of_mem
                  (by simpa only [checkCode] using checked) member
        | «return» fvarId =>
            exact .return
        | unreach type =>
            exact .unreachable
        | oset objectId index value next purity =>
            exact
              .objectSet
                (inductionHypothesis.1 next <|
                  by simpa only [checkCode] using checked)
        | uset objectId index valueId next purity =>
            exact
              .usizeSet
                (inductionHypothesis.1 next <|
                  by simpa only [checkCode] using checked)
        | sset objectId wordIndex offset valueId type next purity =>
            exact
              .scalarSet
                (inductionHypothesis.1 next <|
                  by simpa only [checkCode] using checked)
        | setTag objectId tag next purity =>
            exact
              .setTag
                (inductionHypothesis.1 next <|
                  by simpa only [checkCode] using checked)
        | inc fvarId count check persistent next purity =>
            exact
              .increment
                (inductionHypothesis.1 next <|
                  by simpa only [checkCode] using checked)
        | dec fvarId count check persistent objects next purity =>
            exact
              .decrement
                (inductionHypothesis.1 next <|
                  by simpa only [checkCode] using checked)
        | del fvarId next purity =>
            exact
              .delete
                (inductionHypothesis.1 next <|
                  by simpa only [checkCode] using checked)
      · intro alternative checked
        cases alternative with
        | alt constructorName parameters code purity =>
            cases purity
        | ctorAlt information code purity =>
            exact
              .constructor
                (inductionHypothesis.1 code <|
                  by simpa only [checkAlt] using checked)
        | default code =>
            exact
              .default
                (inductionHypothesis.1 code <|
                  by simpa only [checkAlt] using checked)

/-- Soundness of the code validator alone. -/
theorem checkCode_sound
    {fuel : Nat}
    {currentFunction : Name}
    {currentParameters : List (Param .impure)}
    {code : Code .impure}
    (checked :
      checkCode fuel currentFunction currentParameters code = true) :
    Readiness.CodeSelfCallsReady
      currentFunction currentParameters code :=
  (checkCodeAndAlt_sound currentFunction currentParameters fuel).1
    code checked

/--
Turn the Boolean let-value test into proof-carrying evidence. This is the only
non-structural decision made by the total declaration certifier below.
-/
def certifyLetValue
    (currentFunction : Name)
    (currentParameters : List (Param .impure))
    (value : LetValue .impure) :
    Except String
      (PLift
        (Readiness.LetValueSelfCallReady
          currentFunction currentParameters value)) :=
  if checked :
      checkLetValue currentFunction currentParameters value = true then
    .ok ⟨checkLetValue_sound checked⟩
  else
    .error "self-call arguments do not match the current impure signature"

mutual

  /--
  Total proof-producing traversal of an actual impure case-alternative list.
  The result covers every member of the exact list stored by LCNF.
  -/
  def certifyAlternatives
      (currentFunction : Name)
      (currentParameters : List (Param .impure)) :
      (alternatives : List (Alt .impure)) →
        Except String
          (PLift
            (∀ alternative ∈ alternatives,
              Readiness.AltSelfCallsReady
                currentFunction currentParameters alternative))
    | [] =>
        .ok ⟨by
          intro alternative member
          nomatch member⟩
    | alternative :: alternatives => do
        let ⟨headReady⟩ ←
          certifyAlternative
            currentFunction currentParameters alternative
        let ⟨tailReady⟩ ←
          certifyAlternatives
            currentFunction currentParameters alternatives
        return ⟨by
          intro candidate member
          rcases List.mem_cons.mp member with equality | member
          · exact equality ▸ headReady
          · exact tailReady candidate member⟩

  termination_by alternatives =>
    6 * sizeOf alternatives + 1
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /-- Total proof-producing traversal of one actual impure alternative. -/
  def certifyAlternative
      (currentFunction : Name)
      (currentParameters : List (Param .impure)) :
      (alternative : Alt .impure) →
        Except String
          (PLift
            (Readiness.AltSelfCallsReady
              currentFunction currentParameters alternative))
    | .alt _ _ _ purity =>
        nomatch purity
    | .ctorAlt _ code => do
        let ⟨ready⟩ ←
          certifyCode currentFunction currentParameters code
        return ⟨.constructor ready⟩
    | .default code => do
        let ⟨ready⟩ ←
          certifyCode currentFunction currentParameters code
        return ⟨.default ready⟩

  termination_by alternative =>
    6 * sizeOf alternative + 2
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Total proof-producing traversal of the exact alternative array stored in one
  actual impure cases node.
  -/
  def certifyCases
      (currentFunction : Name)
      (currentParameters : List (Param .impure)) :
      (cases : Cases .impure) →
        Except String
          (PLift
            (∀ alternative ∈ cases.alts.toList,
              Readiness.AltSelfCallsReady
                currentFunction currentParameters alternative))
    | .mk _ _ _ ⟨alternatives⟩ =>
        certifyAlternatives
          currentFunction currentParameters alternatives

  termination_by cases =>
    6 * sizeOf cases + 3
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

  /--
  Total proof-producing traversal of every constructor of actual impure LCNF
  code. Termination follows from the real mutually nested `Code`, `Cases`,
  `Alt`, and alternative-list structure rather than an external fuel estimate.
  -/
  def certifyCode
      (currentFunction : Name)
      (currentParameters : List (Param .impure)) :
      (code : Code .impure) →
        Except String
          (PLift
            (Readiness.CodeSelfCallsReady
              currentFunction currentParameters code))
    | .let declaration next => do
        let ⟨valueReady⟩ ←
          certifyLetValue
            currentFunction currentParameters declaration.value
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.letDecl valueReady nextReady⟩
    | .fun _ _ purity =>
        nomatch purity
    | .jp (.mk _ _ _ _ body) next => do
        let ⟨bodyReady⟩ ←
          certifyCode currentFunction currentParameters body
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.joinPoint bodyReady nextReady⟩
    | .jmp _ _ =>
        .ok ⟨.jump⟩
    | .cases cases => do
        let ⟨alternativesReady⟩ ←
          certifyCases currentFunction currentParameters cases
        return ⟨.cases alternativesReady⟩
    | .return _ =>
        .ok ⟨.return⟩
    | .unreach _ =>
        .ok ⟨.unreachable⟩
    | .oset _ _ _ next => do
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.objectSet nextReady⟩
    | .uset _ _ _ next => do
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.usizeSet nextReady⟩
    | .sset _ _ _ _ _ next => do
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.scalarSet nextReady⟩
    | .setTag _ _ next => do
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.setTag nextReady⟩
    | .inc _ _ _ _ next => do
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.increment nextReady⟩
    | .dec _ _ _ _ _ next => do
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.decrement nextReady⟩
    | .del _ next => do
        let ⟨nextReady⟩ ←
          certifyCode currentFunction currentParameters next
        return ⟨.delete nextReady⟩

  termination_by code =>
    6 * sizeOf code + 4
  decreasing_by
    all_goals
      first
      | decreasing_tactic
      | omega

end

/-- Soundness of the complete impure-declaration validator. -/
theorem checkDeclaration_sound
    {declaration : Decl .impure}
    (checked : checkDeclaration declaration = true) :
    Readiness.DeclSelfCallsReady declaration := by
  cases value_eq : declaration.value with
  | code code =>
      simpa only [Readiness.DeclSelfCallsReady, value_eq] using
        (checkCode_sound <|
          by simpa [checkDeclaration, value_eq] using checked)
  | extern externData =>
      simp only [Readiness.DeclSelfCallsReady, value_eq]

/--
Kernel-checkable evidence that one actual impure declaration satisfies the
self-call representation invariant expected by C emission.
-/
structure DeclarationCertificate (declaration : Decl .impure) : Type where
  ready : Readiness.DeclSelfCallsReady declaration

/--
Expose the whole-body readiness stored by a declaration certificate when the
declaration contains the specified impure code.
-/
theorem DeclarationCertificate.codeSelfCallsReady
    {declaration : Decl .impure}
    {code : Code .impure}
    (certificate : DeclarationCertificate declaration)
    (value_eq : declaration.value = .code code) :
    Readiness.CodeSelfCallsReady declaration.name
      declaration.params.toList code := by
  simpa only [Readiness.DeclSelfCallsReady, value_eq] using
    certificate.ready

/--
Total proof-carrying validation for one actual output declaration of the pinned
`ToImpure` pass. Unlike the diagnostic Boolean checker, this traversal has no
fuel-exhaustion branch.
-/
def certifyDeclaration
    (declaration : Decl .impure) :
    Except String (DeclarationCertificate declaration) := do
  match value_eq : declaration.value with
  | .extern _ =>
      return ⟨by
        simp only [Readiness.DeclSelfCallsReady, value_eq]⟩
  | .code code =>
      let ⟨ready⟩ ←
        certifyCode declaration.name declaration.params.toList code
      return ⟨by
        simpa only [Readiness.DeclSelfCallsReady, value_eq] using ready⟩

end CertiLean.Passes.ToImpureReadiness

namespace CertiLean

open Lean.Compiler.LCNF

namespace EmitC.Readiness.CodeSelfCallsReady

/-- `CodeSelfCallsReady` of a `uset` node implies `CodeSelfCallsReady` of its continuation. -/
theorem usizeSet_next
    (ready :
      CodeSelfCallsReady currentFunction currentParameters
        (.uset objectId index valueId next)) :
    CodeSelfCallsReady currentFunction currentParameters next := by
  cases ready
  assumption

/-- `CodeSelfCallsReady` of an `sset` node implies `CodeSelfCallsReady` of its continuation. -/
theorem scalarSet_next
    (ready :
      CodeSelfCallsReady currentFunction currentParameters
        (.sset objectId index offset valueId type next)) :
    CodeSelfCallsReady currentFunction currentParameters next := by
  cases ready
  assumption

/-- `CodeSelfCallsReady` of an `inc` node implies `CodeSelfCallsReady` of its continuation. -/
theorem increment_next
    (ready :
      CodeSelfCallsReady currentFunction currentParameters
        (.inc objectId count check persistent next)) :
    CodeSelfCallsReady currentFunction currentParameters next := by
  cases ready
  assumption

/-- `CodeSelfCallsReady` of a `dec` node implies `CodeSelfCallsReady` of its continuation. -/
theorem decrement_next
    (ready :
      CodeSelfCallsReady currentFunction currentParameters
        (.dec objectId count check persistent knownObjects next)) :
    CodeSelfCallsReady currentFunction currentParameters next := by
  cases ready
  assumption

/-- `CodeSelfCallsReady` of a `cases` node implies `CodeSelfCallsReady` of the alternative body that `selectAlt?`
selects for `tag`. -/
theorem cases_selected
    (ready :
      CodeSelfCallsReady currentFunction currentParameters
        (.cases caseInfo))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeSelfCallsReady currentFunction currentParameters body := by
  cases ready with
  | cases alternativesReady =>
      exact selectAlt?_of_forall (fun _ _ ready => by cases ready; assumption)
        (fun _ ready => by cases ready; assumption) alternativesReady selection

end EmitC.Readiness.CodeSelfCallsReady

end CertiLean
