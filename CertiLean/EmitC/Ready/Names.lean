/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Ready.Basic
public import CertiLean.EmitC.Resolve

/-!
# Emitted-name readiness

Join arguments are evaluated in the caller state and then written to the join parameters
one after another, so an earlier destination must not be a local that a later argument
reads. `ParameterSeparatedFromArgument` and `JumpCNamesStable` state this over the exact
C identifiers the emitter uses, separately from `FVarId` freshness, with an executable
certifier and lemmas that walk the argument and parameter lists.

The resolver predicates `LetResolverReady`, `ParameterResolverReady` and
`JoinParametersResolverReady` require local lookups to produce exactly the Surface C
local emitted for each let and join-parameter destination, and
`BoxedEntryParametersReady` requires object-pointer parameters on the boxed `_args`
entry. `CodeCNamesReady` combines these throughout a body; checkers lift it to
declarations and the function section, with accessors for parameters, boxed
parameters and code. Closing inversions carry
`CodeCNamesReady` to continuations, join bodies and selected case alternatives.
-/

@[expose] public section

/-!
### Emitted C-name readiness

An ordinary LCNF join evaluates every source argument in the caller state, then
the generated C writes join parameters sequentially. The destination of an
earlier assignment must therefore differ from the emitted local identifier of
every captured variable argument.

This property is stated over the exact `String` identifiers consumed by the C
emitter. It is deliberately separate from `FVarId` freshness:
internalization refreshes semantic free-variable identifiers and C binder names
through different mechanisms.
-/

namespace CertiLean.EmitC.NameReadiness

open Lean
open Lean.Compiler.LCNF
open CertiLean

/--
The emitted C identifier of one join parameter is distinct from the emitted C
identifier of one captured variable argument. Erased arguments are runtime
calls rather than local reads and impose no identifier condition.
-/
def ParameterSeparatedFromArgument
    (context : Direct.Context)
    (parameter : Param .impure) :
    Arg .impure → Prop
  | .erased =>
      True
  | .fvar fvarId =>
      match context.localName fvarId with
      | none => True
      | some sourceName =>
          Direct.binderName parameter.binderName ≠ sourceName

/--
Every parameter destination is separated from every captured variable read in
one LCNF jump.
-/
def JumpCNamesStable
    (context : Direct.Context)
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure)) : Prop :=
  Every
    (fun parameter =>
      Every
        (ParameterSeparatedFromArgument context parameter)
        arguments)
    parameters

private instance
    (predicate : α → Prop)
    [DecidablePred predicate]
    (values : List α) :
    Decidable (Every predicate values) :=
  Every.decidable predicate values

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The string comparisons of this check decide the C names by their UTF-8 bytes (`Utf8.decEq`, which is
`instDecidableEqString` by `Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide
`String.decEq`. -/
private instance
    (context : Direct.Context)
    (parameter : Param .impure)
    (argument : Arg .impure) :
    Decidable
      (ParameterSeparatedFromArgument context parameter argument) := by
  cases argument with
  | erased =>
      exact isTrue trivial
  | fvar fvarId =>
      change
        Decidable
          (match context.localName fvarId with
          | none => True
          | some sourceName =>
              Direct.binderName parameter.binderName ≠ sourceName)
      cases context.localName fvarId <;> infer_instance
  | type type impossible =>
      cases impossible

private instance
    (context : Direct.Context)
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure)) :
    Decidable (JumpCNamesStable context parameters arguments) := by
  unfold JumpCNamesStable
  infer_instance

end ByteComparisons

/-- Check the finite emitted-name condition and retain its kernel proof. -/
@[no_expose] def certifyJumpCNamesStable
    (context : Direct.Context)
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure)) :
    Option
      (PLift (JumpCNamesStable context parameters arguments)) :=
  if h : JumpCNamesStable context parameters arguments then
    some ⟨h⟩
  else
    none

/-- Successful local emission exposes the exact context C identifier. -/
theorem localExpression_name
    {context : Direct.Context}
    {fvarId : FVarId}
    {name : String}
    {type : Surface.CType}
    (emission :
      context.local fvarId = .ok (.local name type)) :
    context.localName fvarId = some name := by
  obtain ⟨_, _, _, hname, -, -, hvalue⟩ := Direct.Context.local_ok emission
  cases hvalue
  exact hname

/--
One parameter destination is distinct from any captured-variable read in the
same jump, not only the argument at the matching list position.
-/
theorem JumpCNamesStable.parameter_fvar_emitted_names_ne
    {context : Direct.Context}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {fvarId : FVarId}
    {arguments : List (Arg .impure)}
    {destination source : String}
    {destinationType sourceType : Surface.CType}
    (stable :
      JumpCNamesStable context
        (parameter :: parameters) arguments)
    (membership :
      Arg.fvar fvarId ∈ arguments)
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destination destinationType))
    (argumentEmission :
      context.local fvarId =
        .ok (.local source sourceType)) :
    destination ≠ source := by
  have hdestination :=
    Direct.parameterExpression_name parameterEmission
  have hsource :=
    localExpression_name argumentEmission
  have hseparated :=
    Every.of_mem stable.1 membership
  change
    (match context.localName fvarId with
    | none => True
    | some sourceName =>
        Direct.binderName parameter.binderName ≠ sourceName)
      at hseparated
  rw [hsource] at hseparated
  simpa [hdestination] using hseparated

private theorem every_arguments_tail
    {context : Direct.Context}
    {argument : Arg .impure}
    {arguments : List (Arg .impure)} :
    (parameters : List (Param .impure)) →
      Every
        (fun parameter =>
          Every
            (ParameterSeparatedFromArgument context parameter)
            (argument :: arguments))
        parameters →
      Every
        (fun parameter =>
          Every
            (ParameterSeparatedFromArgument context parameter)
            arguments)
        parameters
  | [], _ =>
      trivial
  | _ :: parameters, stable =>
      ⟨stable.1.2,
        every_arguments_tail parameters stable.2⟩

/-- Drop only the head argument while retaining every parameter condition. -/
theorem JumpCNamesStable.arguments_tail
    {context : Direct.Context}
    {parameters : List (Param .impure)}
    {argument : Arg .impure}
    {arguments : List (Arg .impure)}
    (stable :
      JumpCNamesStable context parameters
        (argument :: arguments)) :
    JumpCNamesStable context parameters arguments :=
  every_arguments_tail parameters stable

/--
After executing the head assignment, the exact emitted-name condition remains
available for the recursive parameter/argument suffix.
-/
theorem JumpCNamesStable.tail
    {context : Direct.Context}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    {argument : Arg .impure}
    {arguments : List (Arg .impure)}
    (stable :
      JumpCNamesStable context
        (parameter :: parameters)
        (argument :: arguments)) :
    JumpCNamesStable context parameters arguments :=
  every_arguments_tail parameters stable.2

/-!
Join-parameter resolver coherence
-/

/--
The emitter's local resolver selects the exact generated C destination of
one internalized let declaration.
-/
def LetResolverReady
    (context : Direct.Context)
    (declaration : LetDecl .impure) : Prop :=
  ∃ surfaceType,
    Direct.ofImpureType declaration.type = .ok surfaceType ∧
      context.local declaration.fvarId =
        .ok (.local
          (Direct.binderName declaration.binderName) surfaceType)

/--
The emitter resolves a join parameter through the final
internalized local context to the exact Surface-C local expression emitted for
the parameter destination.

This property compares the observable result of type lowering, rather than
requiring decidable equality on kernel expressions.
-/
def ParameterResolverReady
    (context : Direct.Context)
    (parameter : Param .impure) : Prop :=
  ∃ surfaceType,
    Direct.parameterExpression parameter =
        .ok (.local
          (Direct.binderName parameter.binderName) surfaceType) ∧
      context.local parameter.fvarId =
        .ok (.local
          (Direct.binderName parameter.binderName) surfaceType)

/--
Resolver name and type agreement makes local emission definitionally
equal to destination-parameter emission.
-/
theorem ParameterResolverReady.local_eq_parameterExpression
    {context : Direct.Context}
    {parameter : Param .impure}
    (ready : ParameterResolverReady context parameter) :
    context.local parameter.fvarId =
      Direct.parameterExpression parameter := by
  rcases ready with ⟨surfaceType, parameterEmission, localEmission⟩
  rw [parameterEmission, localEmission]

/-- Resolver coherence for every parameter of one declared join. -/
def JoinParametersResolverReady
    (context : Direct.Context)
    (parameters : List (Param .impure)) : Prop :=
  Every (ParameterResolverReady context) parameters

/-- Select one parameter's exact resolver agreement from a join certificate. -/
theorem JoinParametersResolverReady.parameter
    {context : Direct.Context}
    {parameters : List (Param .impure)}
    {parameter : Param .impure}
    (ready : JoinParametersResolverReady context parameters)
    (member : parameter ∈ parameters) :
    ParameterResolverReady context parameter :=
  Every.of_mem ready member

/--
Every parameter of an actual boxed function entry has the object-pointer
representation used by the generated `_args` unpack declarations.

The property is conditional on the exact function information selected by the
emitter. Declarations that do not take the boxed-entry branch impose
no additional condition.
-/
def BoxedEntryParametersReady
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Prop :=
  match Direct.requireFunction baseContext declaration.name with
  | .error _ =>
      True
  | .ok info =>
      if baseContext.closureMaxArgs < declaration.params.size ∧
          info.boxedName = true then
        Every
          (fun parameter =>
            Direct.ofImpureType parameter.type =
              .ok .leanObjectPointer)
          declaration.params.toList
      else
        True

/-- Select the exact parameter representations on the boxed-entry branch. -/
theorem BoxedEntryParametersReady.parameters
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    (ready :
      BoxedEntryParametersReady baseContext declaration)
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true) :
    Every
      (fun parameter =>
        Direct.ofImpureType parameter.type =
          .ok .leanObjectPointer)
      declaration.params.toList := by
  simp [BoxedEntryParametersReady, hinfo, hboxed] at ready
  exact ready

/--
Select one source parameter's exact object-pointer representation from the
boxed-entry certificate.
-/
theorem BoxedEntryParametersReady.parameter
    {baseContext : Direct.Context}
    {declaration : Decl .impure}
    {info : Direct.FunctionInfo}
    {parameter : Param .impure}
    (ready :
      BoxedEntryParametersReady baseContext declaration)
    (hinfo :
      Direct.requireFunction baseContext declaration.name =
        .ok info)
    (hboxed :
      baseContext.closureMaxArgs < declaration.params.size ∧
        info.boxedName = true)
    (member :
      parameter ∈ declaration.params.toList) :
    Direct.ofImpureType parameter.type =
      .ok .leanObjectPointer :=
  Every.of_mem
    (predicate :=
      fun parameter : Param .impure =>
        Direct.ofImpureType parameter.type =
          .ok .leanObjectPointer)
    (value := parameter)
    (ready.parameters hinfo hboxed) member

mutual

  /--
  Every jump reachable through the real impure LCNF syntax resolves to the
  join declaration, has the expected arity, and satisfies the exact
  emitted C-name condition.
  -/
  inductive CodeCNamesReady
      (context : Direct.Context) :
      Code .impure → Prop where
    | letDecl
        (resolverReady :
          LetResolverReady context declaration)
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context (.let declaration next)
    | joinPoint
        (parametersReady :
          JoinParametersResolverReady context
            declaration.params.toList)
        (bodyReady : CodeCNamesReady context declaration.value)
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context (.jp declaration next)
    | jump
        (joinLookup :
          context.joinInfo fvarId = some join)
        (arity :
          arguments.size = join.params.size)
        (names :
          JumpCNamesStable context
            join.params.toList arguments.toList) :
        CodeCNamesReady context (.jmp fvarId arguments)
    | cases
        (alternatives :
          ∀ alternative ∈ cases.alts.toList,
            AltCNamesReady context alternative) :
        CodeCNamesReady context (.cases cases)
    | return :
        CodeCNamesReady context (.return fvarId)
    | unreachable :
        CodeCNamesReady context (.unreach type)
    | objectSet
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context
          (.oset objectId index value next)
    | usizeSet
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context
          (.uset objectId index valueId next)
    | scalarSet
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context (.setTag objectId tag next)
    | increment
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context
          (.inc objectId count check persistent next)
    | decrement
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context
          (.dec objectId count check persistent objects next)
    | delete
        (nextReady : CodeCNamesReady context next) :
        CodeCNamesReady context (.del objectId next)

  /-- Emitted C-name readiness for one real LCNF case alternative. -/
  inductive AltCNamesReady
      (context : Direct.Context) :
      Alt .impure → Prop where
    | constructor
        (codeReady : CodeCNamesReady context code) :
        AltCNamesReady context (.ctorAlt info code)
    | default
        (codeReady : CodeCNamesReady context code) :
        AltCNamesReady context (.default code)

end

/-- Emitted C-name checker failures: fuel exhaustion, a jump to a missing join or with the wrong arity, a jump that
fails `certifyJumpCNamesStable` (`overlappingIdentifier`), a let or parameter destination that is unresolved or
mismatched in the context, and a boxed-entry parameter not emitted as `lean_object *`. -/
inductive CheckError where
  | outOfFuel
  | missingJoin (fvarId : FVarId)
  | jumpArity (expected actual : Nat)
  | overlappingIdentifier
  | unresolvedJoinParameter (fvarId : FVarId)
  | mismatchedJoinParameter (fvarId : FVarId)
  | unresolvedLet (fvarId : FVarId)
  | mismatchedLet (fvarId : FVarId)
  | mismatchedBoxedParameter (fvarId : FVarId)

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/- The string comparisons of this check decide the C names by their UTF-8 bytes (`Utf8.decEq`, which is
`instDecidableEqString` by `Utf8.decEq_eq`), so that a kernel evaluation of an entry check does not decide
`String.decEq`. -/
/-- Check that the resolver maps a let-bound variable to its emitted local. -/
@[no_expose] def checkLetResolver
    (context : Direct.Context)
    (declaration : LetDecl .impure) :
    Except CheckError
      (PLift (LetResolverReady context declaration)) := do
  match typeEmission :
      Direct.ofImpureType declaration.type with
  | .error _ =>
      throw (.unresolvedLet declaration.fvarId)
  | .ok surfaceType =>
      match localEmission :
          context.local declaration.fvarId with
      | .ok (.local localName localType) =>
          if localNameEq :
              localName =
                Direct.binderName declaration.binderName then
            if localTypeEq : localType = surfaceType then
              return ⟨⟨surfaceType, typeEmission, by
                simpa [localNameEq, localTypeEq] using localEmission⟩⟩
            else
              throw (.mismatchedLet declaration.fvarId)
          else
            throw (.mismatchedLet declaration.fvarId)
      | _ =>
          throw (.unresolvedLet declaration.fvarId)

/-- Check the emitted name and type of a resolved join parameter. -/
@[no_expose] def checkParameterResolver
    (context : Direct.Context)
    (parameter : Param .impure) :
    Except CheckError
      (PLift (ParameterResolverReady context parameter)) := do
  match parameterEmission :
      Direct.parameterExpression parameter with
  | .ok (.local parameterName parameterType) =>
      if parameterNameEq :
          parameterName =
            Direct.binderName parameter.binderName then
        match localEmission :
            context.local parameter.fvarId with
        | .ok (.local localName localType) =>
            if localNameEq :
                localName =
                  Direct.binderName parameter.binderName then
              if localTypeEq : localType = parameterType then
                return ⟨⟨parameterType,
                  by
                    simpa [parameterNameEq] using parameterEmission,
                  by
                    simpa [localNameEq, localTypeEq] using
                      localEmission⟩⟩
              else
                throw (.mismatchedJoinParameter parameter.fvarId)
            else
              throw (.mismatchedJoinParameter parameter.fvarId)
        | _ =>
            throw (.unresolvedJoinParameter parameter.fvarId)
      else
        throw (.mismatchedJoinParameter parameter.fvarId)
  | _ =>
      throw (.unresolvedJoinParameter parameter.fvarId)

end ByteComparisons

/-- An internalized section records the raw binder behind every resolved C
name. Comparing those binders can avoid rendering both names. -/
structure Binders (context : Direct.Context) where
  private mk ::
  private name : FVarId → Option Name
  private agrees : ∀ x, context.localName x = (name x).map Direct.binderName

/-- Check the raw binder and the lowered type for both lets and parameters.
Failure defers to the ordinary resolver, which checks emitted identifiers. -/
private def checkRaw {context : Direct.Context} (source : Option (Binders context))
    (x : FVarId) (n : Name) (type : Expr) :
    Option (PLift (∃ ty, Direct.ofImpureType type = .ok ty ∧
      context.local x = .ok (.local (Direct.binderName n) ty))) :=
  match source with
  | none => none
  | some binder =>
    match h : binder.name x with
    | none => none
    | some raw =>
      if equal : Utf8.Name.bytesEq raw n then
        match Direct.ofImpureType type, ht : context.localType x with
        | .ok ty, some t =>
          match he : Direct.ofImpureType t with
          | .error _ => none
          | .ok other =>
            if same : other = ty then
              some ⟨⟨ty, rfl, by
                simp [Direct.Context.local, binder.agrees, h, ht, he, same, Utf8.Name.bytesEq_iff.mp equal]
                rfl⟩⟩
            else none
        | _, _ => none
      else none

/-- A variable with a matching raw binder has the exact name and type
of its destination, even inside a branch or join body. -/
private def checkParameter {context : Direct.Context} (source : Option (Binders context))
    (p : Param .impure) : Except CheckError (PLift (ParameterResolverReady context p)) :=
  match checkRaw source p.fvarId p.binderName p.type with
  | some ready => .ok ⟨by
      obtain ⟨ty, h, eq⟩ := ready.down
      refine ⟨ty, ?_, eq⟩
      simp only [Direct.parameterExpression, h]
      rfl⟩
  | none => checkParameterResolver context p

/-- Use the same raw resolver on every let. -/
private def checkLet {context : Direct.Context} (source : Option (Binders context))
    (d : LetDecl .impure) : Except CheckError (PLift (LetResolverReady context d)) :=
  match checkRaw source d.fvarId d.binderName d.type with
  | some ready => .ok ready
  | none => checkLetResolver context d

/-- The raw parameter shortcut and ordinary resolver agree even on malformed
declarations. On success the proof already fixes both emitted expressions. -/
private theorem parameter_eq {context : Direct.Context} (source : Option (Binders context))
    (p : Param .impure) : checkParameter source p = checkParameterResolver context p := by
  unfold checkParameter
  cases checkRaw source p.fvarId p.binderName p.type with
  | none => rfl
  | some ready =>
    obtain ⟨ty, h, eq⟩ := ready.down
    have emits : Direct.parameterExpression p = .ok (.local (Direct.binderName p.binderName) ty) := by
      simp only [Direct.parameterExpression, h]
      rfl
    unfold checkParameterResolver
    repeat' split
    all_goals first | rfl | grind

/-- The let shortcut changes exactly the path by which its witness is found. -/
private theorem let_eq {context : Direct.Context} (source : Option (Binders context))
    (d : LetDecl .impure) : checkLet source d = checkLetResolver context d := by
  unfold checkLet
  cases checkRaw source d.fvarId d.binderName d.type with
  | none => rfl
  | some ready =>
    obtain ⟨ty, h, eq⟩ := ready.down
    unfold checkLetResolver
    repeat' split
    all_goals first | rfl | grind

/-- Check each resolved join parameter, using raw binders when available. -/
@[no_expose] def checkJoinParametersResolver
    {context : Direct.Context} (source : Option (Binders context)) :
    (parameters : List (Param .impure)) →
      Except CheckError
        (PLift (JoinParametersResolverReady context parameters))
  | [] =>
      .ok ⟨trivial⟩
  | parameter :: parameters => do
      let ⟨headReady⟩ ←
        checkParameter source parameter
      let ⟨tailReady⟩ ←
        checkJoinParametersResolver source parameters
      return ⟨headReady, tailReady⟩

/-- Check that all parameters of a boxed entry have object representation. -/
@[no_expose] def checkBoxedParameterRepresentations :
    (parameters : List (Param .impure)) →
      Except CheckError
        (PLift
          (Every
            (fun parameter =>
              Direct.ofImpureType parameter.type =
                .ok .leanObjectPointer)
            parameters))
  | [] =>
      .ok ⟨trivial⟩
  | parameter :: parameters => do
      match typeEmission :
          Direct.ofImpureType parameter.type with
      | .error _ =>
          throw (.mismatchedBoxedParameter parameter.fvarId)
      | .ok surfaceType =>
          if typeEq : surfaceType = .leanObjectPointer then
            let ⟨tailReady⟩ ←
              checkBoxedParameterRepresentations parameters
            return ⟨by
              constructor
              · rw [typeEq] at typeEmission
                exact typeEmission
              · exact tailReady⟩
          else
            throw (.mismatchedBoxedParameter parameter.fvarId)

/-- Check parameter representations when the declaration requires a boxed entry. -/
@[no_expose] def checkBoxedEntryParameters
    (baseContext : Direct.Context)
    (declaration : Decl .impure) :
    Except CheckError
      (PLift
        (BoxedEntryParametersReady baseContext declaration)) :=
  match hinfo :
      Direct.requireFunction baseContext declaration.name with
  | .error _ =>
      .ok ⟨by
        simp [BoxedEntryParametersReady, hinfo]⟩
  | .ok info =>
      if hboxed :
          baseContext.closureMaxArgs < declaration.params.size ∧
            info.boxedName = true then
        match checkBoxedParameterRepresentations
            declaration.params.toList with
        | .error error =>
            .error error
        | .ok ready =>
            .ok ⟨by
              simp [BoxedEntryParametersReady, hinfo, hboxed]
              exact ready.down⟩
      else
        .ok ⟨by
          simp [BoxedEntryParametersReady, hinfo, hboxed]⟩

private def checkAltWithFuel
    (_fuel : Nat)
    (context : Direct.Context)
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (PLift (CodeCNamesReady context code))) :
    Except CheckError
      (PLift (AltCNamesReady context alternative)) := do
  match halternative : alternative with
  | .ctorAlt _ code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨halternative.symm ▸ .constructor ready⟩
  | .default code =>
      let ⟨ready⟩ ← checkCode code
      return ⟨halternative.symm ▸ .default ready⟩

private def checkAltsWithFuel
    (fuel : Nat)
    (context : Direct.Context)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (PLift (CodeCNamesReady context code))) :
    (alternatives : List (Alt .impure)) →
      Except CheckError
        (PLift
          (∀ alternative ∈ alternatives,
            AltCNamesReady context alternative))
  | [] =>
      .ok ⟨fun _ membership => nomatch membership⟩
  | alternative :: alternatives => do
      let ⟨headReady⟩ ←
        checkAltWithFuel fuel context alternative checkCode
      let ⟨tailReady⟩ ←
        checkAltsWithFuel fuel context checkCode alternatives
      return ⟨fun candidate membership =>
        match List.mem_cons.mp membership with
        | .inl equality =>
            equality ▸ headReady
        | .inr membership =>
            tailReady candidate membership⟩

/-- Traverse all nested bodies with the same source of binder names. -/
private def checkUsing {context : Direct.Context} (source : Option (Binders context)) :
    Nat → (code : Code .impure) → Except CheckError (PLift (CodeCNamesReady context code))
  | 0, _ =>
      .error .outOfFuel
  | fuel + 1, code => do
      match hcode : code with
      | .let declaration next =>
          let ⟨resolverReady⟩ ←
            checkLet source declaration
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .letDecl resolverReady nextReady⟩
      | .jp declaration next =>
          let ⟨parametersReady⟩ ←
            checkJoinParametersResolver source
              declaration.params.toList
          let ⟨bodyReady⟩ ←
            checkUsing source fuel declaration.value
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸
            .joinPoint parametersReady bodyReady nextReady⟩
      | .jmp fvarId arguments =>
          match hjoin : context.joinInfo fvarId with
          | none =>
              throw (.missingJoin fvarId)
          | some join =>
              if harity :
                  arguments.size = join.params.size then
                match certifyJumpCNamesStable context
                    join.params.toList arguments.toList with
                | none =>
                    throw .overlappingIdentifier
                | some names =>
                    return ⟨hcode.symm ▸
                      .jump hjoin harity names.down⟩
              else
                throw
                  (.jumpArity join.params.size arguments.size)
      | .cases cases =>
          let recurse := fun nested =>
            checkUsing source fuel nested
          let ⟨alternatives⟩ ←
            checkAltsWithFuel fuel context recurse
              cases.alts.toList
          return ⟨hcode.symm ▸ .cases alternatives⟩
      | .return _ =>
          return ⟨hcode.symm ▸ .return⟩
      | .unreach _ =>
          return ⟨hcode.symm ▸ .unreachable⟩
      | .oset _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .objectSet nextReady⟩
      | .uset _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .usizeSet nextReady⟩
      | .sset _ _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .scalarSet nextReady⟩
      | .setTag _ _ next =>
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .setTag nextReady⟩
      | .inc _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .increment nextReady⟩
      | .dec _ _ _ _ _ next =>
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .decrement nextReady⟩
      | .del _ next =>
          let ⟨nextReady⟩ ←
            checkUsing source fuel next
          return ⟨hcode.symm ▸ .delete nextReady⟩

/-- Resolver selection leaves the check of a parameter list unchanged. -/
private theorem parameters_eq {context : Direct.Context} (source : Option (Binders context))
    (ps : List (Param .impure)) :
    checkJoinParametersResolver source ps =
      checkJoinParametersResolver (context := context) none ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [checkJoinParametersResolver, parameter_eq, ih]

/-- A raw comparison changes no verdict, even inside a case, join or jump. -/
private theorem using_eq {context : Direct.Context} (source : Option (Binders context))
    (fuel : Nat) (code : Code .impure) :
    checkUsing source fuel code = checkUsing (context := context) none fuel code := by
  induction fuel generalizing code with
  | zero => rfl
  | succ fuel ih =>
    cases code <;> simp only [checkUsing, let_eq, parameters_eq source, ih]

/--
Total proof-producing checker for the emitted C-name condition over all real
impure LCNF code constructors. Fuel exhaustion rejects but cannot manufacture a
certificate.
-/
@[no_expose] def checkCodeWithFuel (fuel : Nat) (context : Direct.Context) (code : Code .impure) :
    Except CheckError
      (PLift (CodeCNamesReady context code)) :=
  checkUsing (context := context) none fuel code

/-- Emitted C-name readiness of a declaration value: `CodeCNamesReady` for a code body, and `True` for an extern. -/
def DeclValueCNamesReady
    (context : Direct.Context) :
    DeclValue .impure → Prop
  | .code code =>
      CodeCNamesReady context code
  | .extern _ =>
      True

/-- Emitted C-name readiness for one exact internalized declaration. -/
structure DeclCNamesReady
    (baseContext : Direct.Context)
    (declaration : Decl .impure) : Prop where
  parameters :
    JoinParametersResolverReady
      (FunctionContext.forDeclaration baseContext declaration)
      declaration.params.toList
  boxedParameters :
    BoxedEntryParametersReady baseContext declaration
  value :
    DeclValueCNamesReady
      (FunctionContext.forDeclaration baseContext declaration)
      declaration.value

/-- Check the parameters, the boxed-entry parameters and, for a code body, the code of one declaration, returning a
`DeclCNamesReady` proof. -/
private def checkDeclWith
    (baseContext : Direct.Context)
    (source : Option (Binders baseContext))
    (declaration : Decl .impure) :
    Except CheckError
      (PLift (DeclCNamesReady baseContext declaration)) := do
  let context :=
    FunctionContext.forDeclaration baseContext declaration
  let names : Option (Binders context) := source.map fun b => ⟨b.name, b.agrees⟩
  let ⟨parametersReady⟩ ←
    checkJoinParametersResolver names declaration.params.toList
  let ⟨boxedParametersReady⟩ ←
    checkBoxedEntryParameters baseContext declaration
  match hvalue : declaration.value with
  | .extern extern =>
      return ⟨{
        parameters := parametersReady
        boxedParameters := boxedParametersReady
        value := by
          simp [DeclValueCNamesReady, hvalue]
      }⟩
  | .code code =>
      let ⟨ready⟩ ←
        checkUsing names (codeFuel code + 1) code
      return ⟨{
        parameters := parametersReady
        boxedParameters := boxedParametersReady
        value := by
          simpa [DeclValueCNamesReady, hvalue] using ready
      }⟩

/-- The context-only entry point retains the ordinary resolver. -/
@[no_expose] def checkDecl (baseContext : Direct.Context) (declaration : Decl .impure) :
    Except CheckError (PLift (DeclCNamesReady baseContext declaration)) :=
  checkDeclWith baseContext none declaration

/-- Emitted C-name readiness (`DeclCNamesReady`) for every declaration of a list. -/
def DeclarationsCNamesReady
    (context : Direct.Context)
    (declarations : List (Decl .impure)) : Prop :=
  Every (DeclCNamesReady context) declarations

/-- Check every declaration of a list with `checkDecl`. -/
def checkDeclarations
    (context : Direct.Context) :
    (declarations : List (Decl .impure)) →
      Except CheckError
        (PLift
          (DeclarationsCNamesReady context declarations)) :=
  Readiness.checkEvery (checkDecl context)

/--
The exact declarations retained from internalization satisfy the
emitted-name condition in the same resolved context passed to C emission.
-/
def FunctionSectionCNamesReady
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) : Prop :=
  DeclarationsCNamesReady
    (resolved.context runtime)
    resolved.internalized.declarations.toList

/-- A declaration gets exactly the same resolver certificate or diagnostic. -/
private theorem decl_eq (context : Direct.Context) (source : Option (Binders context)) :
    checkDeclWith context source = checkDeclWith context none := by
  funext declaration
  simp only [checkDeclWith, parameters_eq, using_eq]

/-- Check every declaration retained by internalization in the resolved context of the function section. -/
@[no_expose] def checkFunctionSection
    (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    Except CheckError
      (PLift (FunctionSectionCNamesReady resolved runtime)) :=
  let locals := resolved.internalized.locals.index
  let binder := fun x => Resolve.localBinderName? (locals.table x) x
  Readiness.checkEvery (checkDeclWith (resolved.context runtime)
    (some ⟨binder, fun _ => rfl⟩)) resolved.internalized.declarations.toList

/-- On every resolved section, checking the raw binders gives exactly the
ordinary declaration checker’s certificate or its original diagnostic. -/
theorem checkFunctionSection_eq (resolved : Resolve.FunctionSection)
    (runtime : Resolve.RuntimeBoundary) :
    checkFunctionSection resolved runtime =
      checkDeclarations (resolved.context runtime) resolved.internalized.declarations.toList := by
  simp only [checkFunctionSection, decl_eq, checkDeclarations]
  rfl

/-- Select one declaration's proof from a complete section certificate. -/
theorem FunctionSectionCNamesReady.declaration
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    (ready :
      FunctionSectionCNamesReady resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList) :
    DeclCNamesReady (resolved.context runtime) declaration :=
  CertiLean.Every.of_mem ready member

/--
Select exact emitted-name readiness for every current parameter of one
internalized declaration.
-/
theorem FunctionSectionCNamesReady.parameters
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    (ready :
      FunctionSectionCNamesReady resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList) :
    JoinParametersResolverReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      declaration.params.toList :=
  (ready.declaration member).parameters

/--
Select the checked boxed-entry parameter representations for one internalized
declaration.
-/
theorem FunctionSectionCNamesReady.boxedParameters
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    (ready :
      FunctionSectionCNamesReady resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList) :
    BoxedEntryParametersReady
      (resolved.context runtime) declaration :=
  (ready.declaration member).boxedParameters

/--
Select exact emitted-name readiness for one code declaration under the
function-local context installed by emission.
-/
theorem FunctionSectionCNamesReady.code
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {declaration : Decl .impure}
    {code : Code .impure}
    (ready :
      FunctionSectionCNamesReady resolved runtime)
    (member :
      declaration ∈
        resolved.internalized.declarations.toList)
    (value : declaration.value = .code code) :
    CodeCNamesReady
      (FunctionContext.forDeclaration
        (resolved.context runtime) declaration)
      code := by
  have declarationReady := ready.declaration member
  simpa [DeclCNamesReady, DeclValueCNamesReady, value] using
    declarationReady.value

end CertiLean.EmitC.NameReadiness

namespace CertiLean

open Lean.Compiler.LCNF

namespace EmitC.NameReadiness.CodeCNamesReady

field_inversions CodeCNamesReady usizeSet.nextReady scalarSet.nextReady increment.nextReady
    decrement.nextReady
case_selection CodeCNamesReady

end EmitC.NameReadiness.CodeCNamesReady

end CertiLean
