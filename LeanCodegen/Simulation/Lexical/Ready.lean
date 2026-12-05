/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Let.PapLowering

/-!
# Readiness of partial-application callables

A partial application names an emitted global function, and Clight evaluates that name
by first consulting the current local environment. In
`PartialApplicationLocalReadiness`, a finite proof-producing check
(`checkCodeWithFuel`, `checkCode`) over the source code and the lowered Clight function
certifies that no callable identifier is among the function's parameters or automatic
variables. The certificate follows the shape of the code and moves through lets, joins,
sequential operations and selected case alternatives. `Environment` extends it to every
body registered in the join environment.

`PartialApplicationReadiness` converts the whole-unit Surface-C check into a
certificate that holds at every memory. `CallableAtEveryMemory` gives each callable's
final-program Clight occurrence at every target memory, and this certificate moves
through the code in the same way. `CodeReadinessTransition` collects the
static source and generated-C readiness facts needed to move from one recursive code
node to the next across sequential operations and selected cases.
-/

/-!
## Function-local readiness for partial-application callables

A partial application names an emitted global function. In Clight, evaluating
that name first consults the current local environment, so an exact execution
proof must know that the callable identifier is absent from the current
function's parameters and automatic variables.

This module supplies a finite proof-producing check over the exact source code
and exact lowered Clight function. The resulting code-shaped certificate moves
through lets, joins, sequential operations, and selected case alternatives in
lockstep with recursive execution.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318

namespace PartialApplicationLocalReadiness

/--
One partial-application callable resolved to an identifier that is absent from
the exact current Clight function's local declaration list.
-/
structure CallableEntry
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (functionName : Name) : Type where
  info : Direct.FunctionInfo
  requireFunctionEmission :
    Direct.requireFunction directContext functionName = .ok info
  identifier : Clight.Ident
  identifierResolution :
    clightContext.identifier info.cName = some identifier
  identifierAbsent :
    identifier ∉
      (function.parameters ++ function.variables).map Prod.fst

/-- The reasons the function-local callable check rejects: fuel exhaustion, a callable with no function information, a
function C name with no Clight identifier, or a callable identifier among the function's parameters or variables. -/
inductive CheckError where
  | outOfFuel
  | missingFunction (functionName : Name)
  | missingIdentifier (functionName : Name) (cName : String)
  | callableIdentifierPresent (functionName : Name) (cName : String)

private def checkCallableEntry
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (functionName : Name) :
    Except CheckError
      (CallableEntry directContext clightContext function functionName) :=
  match requireFunctionEmission :
      Direct.requireFunction directContext functionName with
  | .error _ =>
      .error (.missingFunction functionName)
  | .ok info =>
      match identifierResolution :
          clightContext.identifier info.cName with
      | none =>
          .error (.missingIdentifier functionName info.cName)
      | some identifier =>
          if identifierAbsent :
              identifier ∉
                (function.parameters ++ function.variables).map Prod.fst then
            .ok {
              info
              requireFunctionEmission
              identifier
              identifierResolution
              identifierAbsent
            }
          else
            .error (.callableIdentifierPresent functionName info.cName)

/-- Only partial applications impose a function-local callable obligation. -/
def LetValueReady
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function) :
    LetValue .impure → Type
  | .pap functionName _ =>
      CallableEntry directContext clightContext function functionName
  | _ =>
      Unit

private def checkLetValue
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function) :
    (value : LetValue .impure) →
      Except CheckError
        (LetValueReady directContext clightContext function value)
  | .pap functionName _ =>
      checkCallableEntry directContext clightContext function functionName
  | .lit _ | .erased | .fvar _ _ | .ctor _ _
  | .oproj _ _ | .uproj _ _ | .sproj _ _ _
  | .fap _ _ | .reset _ _ | .reuse _ _ _ _
  | .box _ _ | .unbox _ | .isShared _ =>
      .ok ()

mutual

  /-- Function-local callable readiness through impure LCNF code. -/
  inductive CodeReady
      (directContext : Direct.Context)
      (clightContext : ToClight.Context)
      (function : Clight.Function) :
      Code .impure → Type where
    | letDecl
        (valueReady :
          LetValueReady directContext clightContext function
            declaration.value)
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.let declaration next)
    | joinPoint
        (bodyReady :
          CodeReady directContext clightContext function declaration.value)
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.jp declaration next)
    | jump :
        CodeReady directContext clightContext function
          (.jmp fvarId arguments)
    | cases
        (alternatives :
          AltsReady directContext clightContext function
            cases.alts.toList) :
        CodeReady directContext clightContext function (.cases cases)
    | return :
        CodeReady directContext clightContext function (.return fvarId)
    | unreachable :
        CodeReady directContext clightContext function (.unreach type)
    | objectSet
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.oset objectId index value next)
    | usizeSet
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.uset objectId index valueId next)
    | scalarSet
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.setTag objectId tag next)
    | increment
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.inc objectId count check persistent next)
    | decrement
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.dec objectId count check persistent objects next)
    | delete
        (nextReady :
          CodeReady directContext clightContext function next) :
        CodeReady directContext clightContext function
          (.del objectId next)

  /-- Function-local callable readiness for one real case alternative. -/
  inductive AltReady
      (directContext : Direct.Context)
      (clightContext : ToClight.Context)
      (function : Clight.Function) :
      Alt .impure → Type where
    | constructor
        (codeReady :
          CodeReady directContext clightContext function code) :
        AltReady directContext clightContext function (.ctorAlt info code)
    | default
        (codeReady :
          CodeReady directContext clightContext function code) :
        AltReady directContext clightContext function (.default code)

  /-- Data-retaining readiness for an exact case-alternative list. -/
  inductive AltsReady
      (directContext : Direct.Context)
      (clightContext : ToClight.Context)
      (function : Clight.Function) :
      List (Alt .impure) → Type where
    | nil :
        AltsReady directContext clightContext function []
    | cons
        (headReady :
          AltReady directContext clightContext function alternative)
        (tailReady :
          AltsReady directContext clightContext function alternatives) :
        AltsReady directContext clightContext function
          (alternative :: alternatives)

end

private def checkAltWithFuel
    (_fuel : Nat)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (alternative : Alt .impure)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (CodeReady directContext clightContext function code)) :
    Except CheckError
      (AltReady directContext clightContext function alternative) :=
  match halternative : alternative with
  | .ctorAlt _ code => do
      let ready ← checkCode code
      return halternative.symm ▸ .constructor ready
  | .default code => do
      let ready ← checkCode code
      return halternative.symm ▸ .default ready

private def checkAltsWithFuel
    (fuel : Nat)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (checkCode :
      (code : Code .impure) →
        Except CheckError
          (CodeReady directContext clightContext function code)) :
    (alternatives : List (Alt .impure)) →
      Except CheckError
        (AltsReady directContext clightContext function alternatives)
  | [] =>
      .ok .nil
  | alternative :: alternatives => do
      let headReady ←
        checkAltWithFuel fuel directContext clightContext function
          alternative checkCode
      let tailReady ←
        checkAltsWithFuel fuel directContext clightContext function
          checkCode alternatives
      return .cons headReady tailReady

/--
Fuel-bounded proof-producing traversal. Exhaustion rejects without creating a
certificate.
-/
def checkCodeWithFuel :
    (fuel : Nat) →
    (directContext : Direct.Context) →
    (clightContext : ToClight.Context) →
    (function : Clight.Function) →
    (code : Code .impure) →
      Except CheckError
        (CodeReady directContext clightContext function code)
  | 0, _, _, _, _ =>
      .error .outOfFuel
  | fuel + 1, directContext, clightContext, function, code => do
      match hcode : code with
      | .let declaration next =>
          let valueReady ←
            checkLetValue directContext clightContext function
              declaration.value
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .letDecl valueReady nextReady
      | .jp declaration next =>
          let bodyReady ←
            checkCodeWithFuel fuel directContext clightContext function
              declaration.value
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .joinPoint bodyReady nextReady
      | .jmp _ _ =>
          return hcode.symm ▸ .jump
      | .cases cases =>
          let recurse := fun nested =>
            checkCodeWithFuel fuel directContext clightContext function nested
          let alternatives ←
            checkAltsWithFuel fuel directContext clightContext function
              recurse cases.alts.toList
          return hcode.symm ▸ .cases alternatives
      | .return _ =>
          return hcode.symm ▸ .return
      | .unreach _ =>
          return hcode.symm ▸ .unreachable
      | .oset _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .objectSet nextReady
      | .uset _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .usizeSet nextReady
      | .sset _ _ _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .scalarSet nextReady
      | .setTag _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .setTag nextReady
      | .inc _ _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .increment nextReady
      | .dec _ _ _ _ _ next =>
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .decrement nextReady
      | .del _ next =>
          let nextReady ←
            checkCodeWithFuel fuel directContext clightContext function next
          return hcode.symm ▸ .delete nextReady

namespace CodeReady

/-- Function-local callable readiness of a `let` gives readiness of its bound value. -/
def letDecl_value
    (ready :
      CodeReady directContext clightContext function
        (.let declaration next)) :
    LetValueReady directContext clightContext function declaration.value := by
  cases ready
  assumption

/-- Function-local callable readiness of a `let` gives readiness of its continuation. -/
def letDecl_next
    (ready :
      CodeReady directContext clightContext function
        (.let declaration next)) :
    CodeReady directContext clightContext function next := by
  cases ready
  assumption

/-- Function-local callable readiness of a join-point declaration gives readiness of the join-point body. -/
def joinPoint_body
    (ready :
      CodeReady directContext clightContext function
        (.jp declaration next)) :
    CodeReady directContext clightContext function declaration.value := by
  cases ready
  assumption

/-- Function-local callable readiness of a join-point declaration gives readiness of its continuation. -/
def joinPoint_next
    (ready :
      CodeReady directContext clightContext function
        (.jp declaration next)) :
    CodeReady directContext clightContext function next := by
  cases ready
  assumption

/-- Function-local callable readiness of a `uset` gives readiness of its continuation. -/
def usizeSet_next
    (ready :
      CodeReady directContext clightContext function
        (.uset objectId index valueId next)) :
    CodeReady directContext clightContext function next := by
  cases ready
  assumption

/-- Function-local callable readiness of an `sset` gives readiness of its continuation. -/
def scalarSet_next
    (ready :
      CodeReady directContext clightContext function
        (.sset objectId wordIndex offset valueId type next)) :
    CodeReady directContext clightContext function next := by
  cases ready
  assumption

/-- Function-local callable readiness of an `inc` gives readiness of its continuation. -/
def increment_next
    (ready :
      CodeReady directContext clightContext function
        (.inc objectId count check persistent next)) :
    CodeReady directContext clightContext function next := by
  cases ready
  assumption

/-- Function-local callable readiness of a `dec` gives readiness of its continuation. -/
def decrement_next
    (ready :
      CodeReady directContext clightContext function
        (.dec objectId count check persistent objects next)) :
    CodeReady directContext clightContext function next := by
  cases ready
  assumption

/-- Function-local callable readiness of the constructor alternative body selected by `findCtorBody?`, from readiness of
the alternatives. -/
private noncomputable def selectedCtor
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {alternatives : List (Alt .impure)}
    (ready :
      AltsReady directContext clightContext function alternatives)
    (selection :
      findCtorBody? tag alternatives = some body) :
    CodeReady directContext clightContext function body := by
  cases ready with
  | nil =>
      simp [findCtorBody?] at selection
  | @cons alternative alternatives headReady tailReady =>
      cases alternative with
      | alt name params code impossible =>
          exact False.elim (by cases impossible)
      | ctorAlt info code =>
          by_cases tagEqual : info.cidx = tag
          · have codeEqual : code = body := by
              simpa [findCtorBody?, tagEqual] using selection
            subst body
            cases headReady
            assumption
          · exact
              selectedCtor tailReady
                (by simpa [findCtorBody?, tagEqual] using selection)
      | default code =>
          exact
            selectedCtor tailReady
              (by simpa [findCtorBody?] using selection)

/-- Function-local callable readiness of the default alternative body selected by `findDefaultBody?`, from readiness of
the alternatives. -/
private noncomputable def selectedDefault
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {alternatives : List (Alt .impure)}
    (ready :
      AltsReady directContext clightContext function alternatives)
    (selection :
      findDefaultBody? alternatives = some body) :
    CodeReady directContext clightContext function body := by
  cases ready with
  | nil =>
      simp [findDefaultBody?] at selection
  | @cons alternative alternatives headReady tailReady =>
      cases alternative with
      | alt name params code impossible =>
          exact False.elim (by cases impossible)
      | ctorAlt info code =>
          exact
            selectedDefault tailReady
              (by simpa [findDefaultBody?] using selection)
      | default code =>
          have codeEqual : code = body := by
            simpa [findDefaultBody?] using selection
          subst body
          cases headReady
          assumption

/-- Transfer local-name readiness to the source-selected case alternative. -/
noncomputable def cases_selected
    (ready :
      CodeReady directContext clightContext function (.cases caseInfo))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeReady directContext clightContext function body := by
  cases ready with
  | cases alternatives =>
      unfold selectAlt? at selection
      cases constructorSelection :
          findCtorBody? tag caseInfo.alts.toList with
      | none =>
          rw [constructorSelection] at selection
          exact selectedDefault alternatives selection
      | some constructorBody =>
          rw [constructorSelection] at selection
          have bodyEqual : constructorBody = body :=
            Option.some.inj selection
          subst body
          exact selectedCtor alternatives constructorSelection

end CodeReady

/--
Current-code readiness together with readiness for every body registered in
the exact source join environment.
-/
structure Environment
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (joins : JoinEnv)
    (code : Code .impure) : Prop where
  current :
    Nonempty
      (CodeReady directContext clightContext function code)
  joinBodies :
    ∀ {fvarId : FVarId} {declaration : FunDecl .impure},
      joins fvarId = some declaration →
        Nonempty
          (CodeReady directContext clightContext function
            declaration.value)

namespace Environment

/-- Build the environment at an empty join scope. -/
theorem empty
    (current :
      Nonempty
        (CodeReady directContext clightContext function code)) :
    Environment directContext clightContext function JoinEnv.empty code where
  current := current
  joinBodies found := by
    simp [JoinEnv.empty] at found

/-- Change only the current code while preserving registered join bodies. -/
theorem mapCurrent
    (ready :
      Environment directContext clightContext function joins initialCode)
    (transition :
      Nonempty
          (CodeReady directContext clightContext function initialCode) →
        Nonempty
          (CodeReady directContext clightContext function finalCode)) :
    Environment directContext clightContext function joins finalCode where
  current := transition ready.current
  joinBodies found := ready.joinBodies found

/--
Register one join body's readiness and advance to the join declaration's
continuation.
-/
theorem joinPoint
    (ready :
      Environment directContext clightContext function joins
        (.jp declaration next)) :
    Environment directContext clightContext function
      (joins.insert declaration) next := by
  rcases ready.current with ⟨current⟩
  exact {
    current := ⟨current.joinPoint_next⟩
    joinBodies := by
      intro fvarId selected found
      by_cases identifier_eq : fvarId = declaration.fvarId
      · subst fvarId
        simp only [JoinEnv.insert, beq_self_eq_true, ite_true] at found
        have declaration_eq : declaration = selected :=
          Option.some.inj found
        subst selected
        exact ⟨current.joinPoint_body⟩
      · have identifier_beq :
            (fvarId == declaration.fvarId) = false :=
          beq_false_of_ne identifier_eq
        have oldFound : joins fvarId = some selected := by
          simpa only [JoinEnv.insert, identifier_beq,
            Bool.false_eq_true, ite_false] using found
        exact ready.joinBodies oldFound
  }

/-- Select readiness for a body already registered in the source join map. -/
theorem selectedJoin
    (ready :
      Environment directContext clightContext function joins code)
    (found : joins fvarId = some declaration) :
    Nonempty
      (CodeReady directContext clightContext function declaration.value) :=
  ready.joinBodies found

/--
Enter a registered join body while retaining readiness for every join that
remains in scope.
-/
theorem enterJoin
    (ready :
      Environment directContext clightContext function joins code)
    (found : joins fvarId = some declaration) :
    Environment directContext clightContext function joins
      declaration.value where
  current := ready.selectedJoin found
  joinBodies selected := ready.joinBodies selected

end Environment

end PartialApplicationLocalReadiness

end LeanCodegen.EmitC.Simulation

/-!
## Runtime-ready callable certificates for partial applications

The complete Surface-C check retains an exact definition or declaration for
every `.pap` site. Recursive execution needs the corresponding
final-program Clight occurrence at whichever memory reaches that site.

This module converts the exact whole-unit check into a memory-uniform,
code-shaped certificate. It is independent of syntax paths in the complete
translation unit, so ordinary lets, case alternatives, and join re-entry can
transport it alongside the other lexical readiness certificates.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318

namespace PartialApplicationReadiness

/--
One generated callable whose exact final-program occurrence is available at
every target memory.
-/
structure CallableAtEveryMemory
    (model : ClightSemantics.Model)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (functionName : Name) : Type where
  info : Direct.FunctionInfo
  requireFunctionEmission :
    Direct.requireFunction directContext functionName = .ok info
  occurrence :
    ∀ (memory : model.Memory)
      (source :
        PartialApplicationSourceFunction
          directContext clightContext functionName info),
      PartialApplicationFunctionResolution.Occurrence
        model memory directContext clightContext functionName info source

/-- Only partial applications retain a final-program callable obligation. -/
def LetValueReady
    (model : ClightSemantics.Model)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context) :
    LetValue .impure → Type
  | .pap functionName _ =>
      CallableAtEveryMemory model directContext clightContext functionName
  | _ =>
      Unit

mutual

  /-- Final-program callable readiness through every impure LCNF code node. -/
  inductive CodeReady
      (model : ClightSemantics.Model)
      (directContext : Direct.Context)
      (clightContext : ToClight.Context) :
      Code .impure → Type where
    | letDecl
        (valueReady :
          LetValueReady model directContext clightContext declaration.value)
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.let declaration next)
    | joinPoint
        (bodyReady :
          CodeReady model directContext clightContext declaration.value)
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.jp declaration next)
    | jump :
        CodeReady model directContext clightContext
          (.jmp fvarId arguments)
    | cases
        (alternatives :
          AltsReady model directContext clightContext
            cases.alts.toList) :
        CodeReady model directContext clightContext (.cases cases)
    | return :
        CodeReady model directContext clightContext (.return fvarId)
    | unreachable :
        CodeReady model directContext clightContext (.unreach type)
    | objectSet
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.oset objectId index value next)
    | usizeSet
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.uset objectId index valueId next)
    | scalarSet
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.sset objectId wordIndex offset valueId type next)
    | setTag
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.setTag objectId tag next)
    | increment
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.inc objectId count check persistent next)
    | decrement
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.dec objectId count check persistent objects next)
    | delete
        (nextReady :
          CodeReady model directContext clightContext next) :
        CodeReady model directContext clightContext
          (.del objectId next)

  /-- Final-program callable readiness for one real case alternative. -/
  inductive AltReady
      (model : ClightSemantics.Model)
      (directContext : Direct.Context)
      (clightContext : ToClight.Context) :
      Alt .impure → Type where
    | constructor
        (codeReady :
          CodeReady model directContext clightContext code) :
        AltReady model directContext clightContext (.ctorAlt info code)
    | default
        (codeReady :
          CodeReady model directContext clightContext code) :
        AltReady model directContext clightContext (.default code)

  /-- Data-retaining final-program readiness for an alternative list. -/
  inductive AltsReady
      (model : ClightSemantics.Model)
      (directContext : Direct.Context)
      (clightContext : ToClight.Context) :
      List (Alt .impure) → Type where
    | nil :
        AltsReady model directContext clightContext []
    | cons
        (headReady :
          AltReady model directContext clightContext alternative)
        (tailReady :
          AltsReady model directContext clightContext alternatives) :
        AltsReady model directContext clightContext
          (alternative :: alternatives)

end

/--
Convert one exact whole-unit callable entry into its memory-uniform
final-program certificate.
-/
noncomputable def CallableAtEveryMemory.ofSurface
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model certified.program)
    {directContext : Direct.Context}
    {functionName : Name}
    (entry :
      PartialApplicationCallableReadiness.CallableEntry directContext
        certified.surfaceUnit functionName) :
    CallableAtEveryMemory
      model directContext clightContext functionName where
  info := entry.info
  requireFunctionEmission := entry.requireFunctionEmission
  occurrence memory source :=
    LeanCodegen.EmitC.Simulation.Program.Certificate.partialApplicationFunctionOccurrenceOfCallableEntry
      certified (globalLaws.atMemory memory) entry source rfl

/-- Convert the retained Surface-C obligation for one let value. -/
noncomputable def LetValueReady.ofSurface
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {clightContext : ToClight.Context}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {model : ClightSemantics.Model}
    (certified :
      Program.Certificate moduleName declarationNames output
        resolved runtime clightContext runtimeHeader main)
    (globalLaws :
      LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
        model certified.program)
    (directContext : Direct.Context) :
    (value : LetValue .impure) →
    PartialApplicationCallableReadiness.LetValueReady
        directContext certified.surfaceUnit value →
      LetValueReady model directContext clightContext value
  | .pap _ _, entry =>
      CallableAtEveryMemory.ofSurface certified globalLaws entry
  | .lit _, _ | .erased, _ | .fvar _ _, _ | .ctor _ _, _
  | .oproj _ _, _ | .uproj _ _, _ | .sproj _ _ _, _
  | .fap _ _, _ | .reset _ _, _ | .reuse _ _ _ _, _
  | .box _ _, _ | .unbox _, _ | .isShared _, _ =>
      ()

mutual

  /-- Convert exact Surface-C callable readiness for one complete code tree. -/
  noncomputable def CodeReady.ofSurface
      {moduleName : Name}
      {declarationNames : Array Name}
      {output : String}
      {resolved : Resolve.FunctionSection}
      {runtime : Resolve.RuntimeBoundary}
      {clightContext : ToClight.Context}
      {runtimeHeader : Program.HeaderBoundary}
      {main : Clight.Ident}
      {model : ClightSemantics.Model}
      (certified :
        Program.Certificate moduleName declarationNames output
          resolved runtime clightContext runtimeHeader main)
      (globalLaws :
        LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
          model certified.program)
      (directContext : Direct.Context)
      {code : Code .impure} :
      PartialApplicationCallableReadiness.CodeReady
          directContext certified.surfaceUnit code →
        CodeReady model directContext clightContext code
    | .letDecl valueReady nextReady =>
        .letDecl
          (LetValueReady.ofSurface certified globalLaws directContext _
            valueReady)
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .joinPoint bodyReady nextReady =>
        .joinPoint
          (CodeReady.ofSurface certified globalLaws directContext bodyReady)
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .jump =>
        .jump
    | .cases alternatives =>
        .cases
          (AltsReady.ofSurface certified globalLaws directContext
            alternatives)
    | .return =>
        .return
    | .unreachable =>
        .unreachable
    | .objectSet nextReady =>
        .objectSet
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .usizeSet nextReady =>
        .usizeSet
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .scalarSet nextReady =>
        .scalarSet
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .setTag nextReady =>
        .setTag
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .increment nextReady =>
        .increment
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .decrement nextReady =>
        .decrement
          (CodeReady.ofSurface certified globalLaws directContext nextReady)
    | .delete nextReady =>
        .delete
          (CodeReady.ofSurface certified globalLaws directContext nextReady)

  /-- Convert exact Surface-C callable readiness for one alternative. -/
  noncomputable def AltReady.ofSurface
      {moduleName : Name}
      {declarationNames : Array Name}
      {output : String}
      {resolved : Resolve.FunctionSection}
      {runtime : Resolve.RuntimeBoundary}
      {clightContext : ToClight.Context}
      {runtimeHeader : Program.HeaderBoundary}
      {main : Clight.Ident}
      {model : ClightSemantics.Model}
      (certified :
        Program.Certificate moduleName declarationNames output
          resolved runtime clightContext runtimeHeader main)
      (globalLaws :
        LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
          model certified.program)
      (directContext : Direct.Context)
      {alternative : Alt .impure} :
      PartialApplicationCallableReadiness.AltReady
          directContext certified.surfaceUnit alternative →
        AltReady model directContext clightContext alternative
    | .constructor codeReady =>
        .constructor
          (CodeReady.ofSurface certified globalLaws directContext codeReady)
    | .default codeReady =>
        .default
          (CodeReady.ofSurface certified globalLaws directContext codeReady)

  /-- Convert exact Surface-C callable readiness for alternatives. -/
  noncomputable def AltsReady.ofSurface
      {moduleName : Name}
      {declarationNames : Array Name}
      {output : String}
      {resolved : Resolve.FunctionSection}
      {runtime : Resolve.RuntimeBoundary}
      {clightContext : ToClight.Context}
      {runtimeHeader : Program.HeaderBoundary}
      {main : Clight.Ident}
      {model : ClightSemantics.Model}
      (certified :
        Program.Certificate moduleName declarationNames output
          resolved runtime clightContext runtimeHeader main)
      (globalLaws :
        LeanObjectTagClight.ProgramGlobalEnvironmentLawsAtEveryMemory
          model certified.program)
      (directContext : Direct.Context)
      {alternatives : List (Alt .impure)} :
      PartialApplicationCallableReadiness.AltsReady
          directContext certified.surfaceUnit alternatives →
        AltsReady model directContext clightContext alternatives
    | .nil =>
        .nil
    | .cons headReady tailReady =>
        .cons
          (AltReady.ofSurface certified globalLaws directContext headReady)
          (AltsReady.ofSurface certified globalLaws directContext tailReady)

end

namespace CodeReady

/-- Final-program callable readiness of a `let` gives readiness of its bound value. -/
def letDecl_value
    (ready :
      CodeReady model directContext clightContext
        (.let declaration next)) :
    LetValueReady model directContext clightContext declaration.value := by
  cases ready
  assumption

/-- Final-program callable readiness of a `let` gives readiness of its continuation. -/
def letDecl_next
    (ready :
      CodeReady model directContext clightContext
        (.let declaration next)) :
    CodeReady model directContext clightContext next := by
  cases ready
  assumption

/-- Final-program callable readiness of a join-point declaration gives readiness of the join-point body. -/
def joinPoint_body
    (ready :
      CodeReady model directContext clightContext
        (.jp declaration next)) :
    CodeReady model directContext clightContext declaration.value := by
  cases ready
  assumption

/-- Final-program callable readiness of a join-point declaration gives readiness of its continuation. -/
def joinPoint_next
    (ready :
      CodeReady model directContext clightContext
        (.jp declaration next)) :
    CodeReady model directContext clightContext next := by
  cases ready
  assumption

/-- Final-program callable readiness of a `uset` gives readiness of its continuation. -/
def usizeSet_next
    (ready :
      CodeReady model directContext clightContext
        (.uset objectId index valueId next)) :
    CodeReady model directContext clightContext next := by
  cases ready
  assumption

/-- Final-program callable readiness of an `sset` gives readiness of its continuation. -/
def scalarSet_next
    (ready :
      CodeReady model directContext clightContext
        (.sset objectId wordIndex offset valueId type next)) :
    CodeReady model directContext clightContext next := by
  cases ready
  assumption

/-- Final-program callable readiness of an `inc` gives readiness of its continuation. -/
def increment_next
    (ready :
      CodeReady model directContext clightContext
        (.inc objectId count check persistent next)) :
    CodeReady model directContext clightContext next := by
  cases ready
  assumption

/-- Final-program callable readiness of a `dec` gives readiness of its continuation. -/
def decrement_next
    (ready :
      CodeReady model directContext clightContext
        (.dec objectId count check persistent objects next)) :
    CodeReady model directContext clightContext next := by
  cases ready
  assumption

end CodeReady

namespace AltsReady

/-- Select readiness for one exact alternative by list membership. -/
noncomputable def get
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {alternative : Alt .impure} :
    (alternatives : List (Alt .impure)) →
    AltsReady model directContext clightContext alternatives →
    alternative ∈ alternatives →
      AltReady model directContext clightContext alternative
  | [], .nil, membership =>
      False.elim (by simp at membership)
  | head :: tail, .cons headReady tailReady, membership => by
      classical
      exact
        if equality : alternative = head then
          equality ▸ headReady
        else
          get tail tailReady (by simpa [equality] using membership)

end AltsReady

namespace CodeReady

/-- Final-program callable readiness of the constructor alternative body selected by `findCtorBody?`, from readiness of
the alternatives. -/
private noncomputable def selected_ctor
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {alternatives : List (Alt .impure)}
    (alternativesReady :
      AltsReady model directContext clightContext alternatives)
    (selection :
      findCtorBody? tag alternatives = some body) :
    CodeReady model directContext clightContext body := by
  cases alternativesReady with
  | nil =>
      simp [findCtorBody?] at selection
  | @cons alternative alternatives headReady tailReady =>
      cases alternative with
      | alt name params code impossible =>
          exact False.elim (by cases impossible)
      | ctorAlt info code =>
          by_cases tagEqual : info.cidx = tag
          · have codeEqual : code = body := by
              simpa [findCtorBody?, tagEqual] using selection
            subst body
            cases headReady
            assumption
          · exact
              selected_ctor tailReady
                (by simpa [findCtorBody?, tagEqual] using selection)
      | default code =>
          exact
            selected_ctor tailReady
              (by simpa [findCtorBody?] using selection)

/-- Final-program callable readiness of the default alternative body selected by `findDefaultBody?`, from readiness of
the alternatives. -/
private noncomputable def selected_default
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {alternatives : List (Alt .impure)}
    (alternativesReady :
      AltsReady model directContext clightContext alternatives)
    (selection :
      findDefaultBody? alternatives = some body) :
    CodeReady model directContext clightContext body := by
  cases alternativesReady with
  | nil =>
      simp [findDefaultBody?] at selection
  | @cons alternative alternatives headReady tailReady =>
      cases alternative with
      | alt name params code impossible =>
          exact False.elim (by cases impossible)
      | ctorAlt info code =>
          exact
            selected_default tailReady
              (by simpa [findDefaultBody?] using selection)
      | default code =>
          have codeEqual : code = body := by
            simpa [findDefaultBody?] using selection
          subst body
          cases headReady
          assumption

/-- Transfer readiness to the exact source-selected case alternative. -/
noncomputable def cases_selected
    (ready :
      CodeReady model directContext clightContext (.cases caseInfo))
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeReady model directContext clightContext body := by
  cases ready with
  | cases alternativesReady =>
      unfold selectAlt? at selection
      cases constructorSelection :
          findCtorBody? tag caseInfo.alts.toList with
      | none =>
          rw [constructorSelection] at selection
          exact selected_default alternativesReady selection
      | some constructorBody =>
          rw [constructorSelection] at selection
          have bodyEqual : constructorBody = body :=
            Option.some.inj selection
          subst body
          exact selected_ctor alternativesReady constructorSelection

end CodeReady

end PartialApplicationReadiness

end LeanCodegen.EmitC.Simulation

namespace LeanCodegen

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

/--
All static source and generated-C readiness facts needed to move from one
recursive code node to another.
-/
structure CodeReadinessTransition
    (directContext : EmitC.Direct.Context)
    (initialCode finalCode : Code .impure) : Prop where
  source :
    ∀ {globals limits scope},
      CodeReady globals limits scope initialCode →
        CodeReady globals limits scope finalCode
  cNames :
    EmitC.NameReadiness.CodeCNamesReady directContext initialCode →
      EmitC.NameReadiness.CodeCNamesReady directContext finalCode
  joinResolution :
    Nonempty
        (EmitC.JoinResolutionReadiness.CodeReady
          directContext initialCode) →
      Nonempty
        (EmitC.JoinResolutionReadiness.CodeReady
          directContext finalCode)
  jumpTypes :
    EmitC.Readiness.CodeJumpTypesReady directContext initialCode →
      EmitC.Readiness.CodeJumpTypesReady directContext finalCode
  objectRepresentations :
    EmitC.ObjectRepresentationReadiness.CodeReady
        directContext initialCode →
      EmitC.ObjectRepresentationReadiness.CodeReady
        directContext finalCode
  selfCalls :
    EmitC.Readiness.CodeSelfCallsReady directContext.currentFunction
        directContext.currentParameters.toList initialCode →
      EmitC.Readiness.CodeSelfCallsReady directContext.currentFunction
        directContext.currentParameters.toList finalCode
  partialApplications :
    ∀ {model : ClightSemantics.Model}
        {clightContext : EmitC.ToClight.Context},
      Nonempty
          (EmitC.Simulation.PartialApplicationReadiness.CodeReady
            model directContext clightContext initialCode) →
        Nonempty
          (EmitC.Simulation.PartialApplicationReadiness.CodeReady
            model directContext clightContext finalCode)
  partialApplicationLocals :
    ∀ {clightContext : EmitC.ToClight.Context}
        {function : Clight.Function},
      Nonempty
          (EmitC.Simulation.PartialApplicationLocalReadiness.CodeReady
            directContext clightContext function initialCode) →
        Nonempty
          (EmitC.Simulation.PartialApplicationLocalReadiness.CodeReady
            directContext clightContext function finalCode)

namespace CodeReadinessTransition

/-- The readiness facts move from a `uset` to its continuation (`CodeReadinessTransition`). -/
theorem usizeSetNext :
    CodeReadinessTransition directContext
      (.uset objectId index valueId next) next where
  source := CodeReady.usizeSet_next
  cNames := EmitC.NameReadiness.CodeCNamesReady.usizeSet_next
  joinResolution :=
    EmitC.JoinResolutionReadiness.CodeReady.usizeSet_next
  jumpTypes := EmitC.Readiness.CodeJumpTypesReady.usizeSet_next
  objectRepresentations :=
    EmitC.ObjectRepresentationReadiness.CodeReady.usizeSet_next
  selfCalls := EmitC.Readiness.CodeSelfCallsReady.usizeSet_next
  partialApplications := fun ⟨ready⟩ => ⟨ready.usizeSet_next⟩
  partialApplicationLocals := fun ⟨ready⟩ => ⟨ready.usizeSet_next⟩

/-- The readiness facts move from an `sset` to its continuation (`CodeReadinessTransition`). -/
theorem scalarSetNext :
    CodeReadinessTransition directContext
      (.sset objectId index offset valueId type next) next where
  source := CodeReady.scalarSet_next
  cNames := EmitC.NameReadiness.CodeCNamesReady.scalarSet_next
  joinResolution :=
    EmitC.JoinResolutionReadiness.CodeReady.scalarSet_next
  jumpTypes := EmitC.Readiness.CodeJumpTypesReady.scalarSet_next
  objectRepresentations :=
    EmitC.ObjectRepresentationReadiness.CodeReady.scalarSet_next
  selfCalls := EmitC.Readiness.CodeSelfCallsReady.scalarSet_next
  partialApplications := fun ⟨ready⟩ => ⟨ready.scalarSet_next⟩
  partialApplicationLocals := fun ⟨ready⟩ => ⟨ready.scalarSet_next⟩

/-- The readiness facts move from an `inc` to its continuation (`CodeReadinessTransition`). -/
theorem incrementNext :
    CodeReadinessTransition directContext
      (.inc objectId count check persistent next) next where
  source := CodeReady.increment_next
  cNames := EmitC.NameReadiness.CodeCNamesReady.increment_next
  joinResolution :=
    EmitC.JoinResolutionReadiness.CodeReady.increment_next
  jumpTypes := EmitC.Readiness.CodeJumpTypesReady.increment_next
  objectRepresentations :=
    EmitC.ObjectRepresentationReadiness.CodeReady.increment_next
  selfCalls := EmitC.Readiness.CodeSelfCallsReady.increment_next
  partialApplications := fun ⟨ready⟩ => ⟨ready.increment_next⟩
  partialApplicationLocals := fun ⟨ready⟩ => ⟨ready.increment_next⟩

/-- The readiness facts move from a `dec` to its continuation (`CodeReadinessTransition`). -/
theorem decrementNext :
    CodeReadinessTransition directContext
      (.dec objectId count check persistent knownObjects next) next where
  source := CodeReady.decrement_next
  cNames := EmitC.NameReadiness.CodeCNamesReady.decrement_next
  joinResolution :=
    EmitC.JoinResolutionReadiness.CodeReady.decrement_next
  jumpTypes := EmitC.Readiness.CodeJumpTypesReady.decrement_next
  objectRepresentations :=
    EmitC.ObjectRepresentationReadiness.CodeReady.decrement_next
  selfCalls := EmitC.Readiness.CodeSelfCallsReady.decrement_next
  partialApplications := fun ⟨ready⟩ => ⟨ready.decrement_next⟩
  partialApplicationLocals := fun ⟨ready⟩ => ⟨ready.decrement_next⟩

/-- The readiness facts move from a `cases` to the alternative body that `selectAlt?` selects for `tag`
(`CodeReadinessTransition`). -/
theorem casesSelected
    (selection :
      selectAlt? tag caseInfo.alts.toList = some body) :
    CodeReadinessTransition directContext
      (.cases caseInfo) body where
  source := fun ready => CodeReady.cases_selected ready selection
  cNames := fun ready =>
    EmitC.NameReadiness.CodeCNamesReady.cases_selected ready selection
  joinResolution := fun ready =>
    EmitC.JoinResolutionReadiness.CodeReady.cases_selected
      ready selection
  jumpTypes := fun ready =>
    EmitC.Readiness.CodeJumpTypesReady.cases_selected ready selection
  objectRepresentations := fun ready =>
    EmitC.ObjectRepresentationReadiness.CodeReady.cases_selected
      ready selection
  selfCalls := fun ready =>
    EmitC.Readiness.CodeSelfCallsReady.cases_selected ready selection
  partialApplications := fun ⟨ready⟩ =>
    ⟨ready.cases_selected selection⟩
  partialApplicationLocals := fun ⟨ready⟩ =>
    ⟨ready.cases_selected selection⟩

end CodeReadinessTransition

end LeanCodegen
