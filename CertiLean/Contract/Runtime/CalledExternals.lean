/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Link
public import CertiLean.Source.ClaimExternal

/-!
# The external functions that a set of functions calls, computed from their bodies

`GeneratedRuntime.IncludesOn E` asks for the helper contracts of the generated runtime at the
external functions of `E` only. This module computes `E` from the Clight bodies of a list of
internal functions of a program, instead of listing it by hand:

* `Clight.Statement.calleeIdentifiers`: the identifiers of the variables that are the function
  expressions of the calls of a statement;
* `Source.Claim.calleesOf program functions`: those of the bodies of the internal functions that
  `program` defines at the identifiers of `functions`;
* `Source.Claim.CalledExternals program functions`: the external functions that `program` defines
  at those callee identifiers;
* `Source.Claim.callsClosedCheck program functions`: the Boolean check, which the kernel
  evaluates, that each identifier of `functions` defines an internal function whose calls are
  direct and not shadowed by parameters or locals. A resolved callee must have its declared
  type and be external or internal to `functions`. An undeclared global cannot resolve;
* `Source.Claim.externalCallsClosed_of_callsClosedCheck`: then the internal functions of
  `functions` (`DefinedFunctions`) are closed under calls into themselves and into
  `CalledExternals` at every runtime interface (`externalCallsClosed_of_resolved`);
* `Source.Claim.calledExternalsCheck program functions allowed`: the Boolean check that every
  external function of `CalledExternals` is in the list `allowed`
  (`Source.Claim.mem_of_calledExternalsCheck`);
* `GeneratedRuntime.Steps.of_callsClosedCheck`: a run of the call of one of them from `stop` that
  returns at the generated runtime over `runtime` is a run at `runtime` when `runtime` meets the
  helper contracts at `CalledExternals` (`GeneratedRuntime.IncludesOn`).

All hold for every program, list of identifiers, runtime interface and identifier set.
-/

@[expose] public section

namespace CertiLean.CompCert.V318

mutual
/-- The identifiers of the variables that are the function expressions of the calls of the
statement, in order (a call through any other expression contributes none). -/
def Clight.Statement.calleeIdentifiers : Clight.Statement → List Clight.Ident
  | .call _ (.variable identifier _) _ => [identifier]
  | .sequence first second => first.calleeIdentifiers ++ second.calleeIdentifiers
  | .ifThenElse _ thenBranch elseBranch =>
    thenBranch.calleeIdentifiers ++ elseBranch.calleeIdentifiers
  | .loop body increment => body.calleeIdentifiers ++ increment.calleeIdentifiers
  | .switch _ statements => statements.calleeIdentifiers
  | .label _ body => body.calleeIdentifiers
  | _ => []

/-- The identifiers of the variables that are the function expressions of the calls of the
labeled statements, in order. -/
def Clight.LabeledStatements.calleeIdentifiers : Clight.LabeledStatements → List Clight.Ident
  | .nil => []
  | .cons _ statement tail => statement.calleeIdentifiers ++ tail.calleeIdentifiers
end

end CertiLean.CompCert.V318

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

/-- The callee identifiers of the bodies of the internal functions that `program` defines at the
identifiers of `functions`. -/
def calleesOf (program : CheckedProgram) (functions : List Clight.Ident) : List Clight.Ident :=
  functions.flatMap fun identifier =>
    match program.input.definitions.lookup identifier with
    | some (.function (.internal function)) => function.body.calleeIdentifiers
    | _ => []

/-- The internal functions that `program` defines at the identifiers of `functions`. -/
def DefinedFunctions (program : CheckedProgram) (functions : List Clight.Ident)
    (function : Clight.Function) : Prop :=
  ∃ identifier ∈ functions,
    program.input.definitions.lookup identifier = some (.function (.internal function))

/-- **The external functions that the functions of `functions` call**: those that `program`
defines at a callee identifier of their bodies (`calleesOf`). -/
def CalledExternals (program : CheckedProgram) (functions : List Clight.Ident)
    (external : Clight.ExternalFunction) : Prop :=
  ∃ identifier ∈ calleesOf program functions, ∃ argumentTypes resultType convention,
    program.input.definitions.lookup identifier =
      some (.function (.external external argumentTypes resultType convention))

/-- The callee predicate of `functions`: a variable whose identifier is a callee of
`calleesOf program functions`. Each declared target must be a function of the right type,
either external or internal to `functions`. A missing declaration cannot resolve because
`callsClosedCheck` also excludes shadowing by parameters and locals. This check concerns
determinism alone. A total claim must separately prove an execution on every input. -/
def calledCallee (program : CheckedProgram) (functions : List Clight.Ident) :
    Clight.Expr → Bool
  | .variable identifier type =>
    (calleesOf program functions).contains identifier &&
      match program.input.definitions.lookup identifier with
      | some (.function fundef) =>
        typeBeq type (ClightSemantics.fundefType fundef) &&
          match fundef with
          | .internal _ => functions.contains identifier
          | .external .. => true
      | none => true
      | _ => false
  | _ => false

/-- Every identifier of `functions` defines an internal function of `program` whose body calls only
`calledCallee program functions` and whose parameters and locals avoid the identifiers of
`calleesOf program functions`. -/
def callsClosedCheck (program : CheckedProgram) (functions : List Clight.Ident) : Bool :=
  functions.all fun identifier =>
    match program.input.definitions.lookup identifier with
    | some (.function (.internal function)) =>
      function.body.callsWithin (calledCallee program functions) &&
        (calleesOf program functions).all fun callee =>
          !((function.parameters ++ function.variables).map Prod.fst).contains callee
    | _ => false

/-- **`ExternalCallsClosed` at the external functions computed from the bodies.** If
`callsClosedCheck program functions` holds and the definition names of `program` are distinct,
the internal functions that `program` defines at the identifiers of `functions` are closed under
calls into themselves and into the external functions that their bodies call (`CalledExternals`),
with the callee predicate `calledCallee program functions`
(`externalCallsClosed_of_resolved`), at every runtime interface. -/
theorem externalCallsClosed_of_callsClosedCheck {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {functions : List Clight.Ident}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (check : callsClosedCheck program functions = true) :
    ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) (DefinedFunctions program functions)
      (CalledExternals program functions) (calledCallee program functions) := by
  have check := List.all_eq_true.mp check
  have internal : ∀ {function}, DefinedFunctions program functions function →
      function.body.callsWithin (calledCallee program functions) = true ∧
        ∀ callee ∈ calleesOf program functions, callee ∉
          (function.parameters ++ function.variables).map Prod.fst := by
    rintro function ⟨identifier, member, hidentifier⟩
    have h := check identifier member
    rw [hidentifier] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨h.1, fun callee hcallee hmem => ?_⟩
    have hc : ((function.parameters ++ function.variables).map Prod.fst).contains callee =
        true := by
      simpa using hmem
    have := h.2 callee hcallee
    rw [hc] at this
    cases this
  refine externalCallsClosed_of_resolved namesNodup (fun h => (internal h).1) ?_
  intro expression h
  cases expression with
  | «variable» identifier type =>
    simp only [calledCallee, Bool.and_eq_true] at h
    obtain ⟨hcallee, htype⟩ := h
    have hcallee : identifier ∈ calleesOf program functions := by simpa using hcallee
    refine ⟨identifier, type, rfl, fun hS => (internal hS).2 identifier hcallee, ?_⟩
    intro present
    split at htype
    · rename_i fundef hfundef
      simp only [Bool.and_eq_true] at htype
      cases eq_of_typeBeq htype.1
      refine ⟨fundef, rfl, EndToEnd.mem_of_lookup hfundef, ?_⟩
      cases fundef with
      | internal function =>
        exact .inl ⟨function, rfl, identifier, by simpa using htype.2, hfundef⟩
      | external external argumentTypes resultType convention =>
        exact .inr ⟨external, argumentTypes, resultType, convention, rfl,
          identifier, hcallee, argumentTypes, resultType, convention, hfundef⟩
    · -- Evaluation of an unshadowed global entails membership in the program.
      rename_i missing
      obtain ⟨entry, member, rfl⟩ := List.mem_map.mp present
      have h := List.lookup_eq_none_iff.mp missing entry member
      simp at h
    · cases htype
  | _ => cases h

/-- Whether every external function that `program` defines at a callee identifier of the bodies
of `functions` (`calleesOf`) is in `allowed`. -/
def calledExternalsCheck (program : CheckedProgram) (functions : List Clight.Ident)
    (allowed : List Clight.ExternalFunction) : Bool :=
  (calleesOf program functions).all fun identifier =>
    match program.input.definitions.lookup identifier with
    | some (.function (.external external _ _ _)) => allowed.contains external
    | _ => true

/-- **The called externals from a Boolean check.** If `calledExternalsCheck program functions
allowed` holds, every external function that the functions of `functions` call in `program`
(`CalledExternals`) is in `allowed`. -/
theorem mem_of_calledExternalsCheck {program : CheckedProgram} {functions : List Clight.Ident}
    {allowed : List Clight.ExternalFunction}
    (check : calledExternalsCheck program functions allowed = true)
    {external : Clight.ExternalFunction} (called : CalledExternals program functions external) :
    external ∈ allowed := by
  obtain ⟨identifier, member, argumentTypes, resultType, convention, lookup⟩ := called
  have := List.all_eq_true.mp check identifier member
  rw [lookup] at this
  simpa using this

end CertiLean.Source.Claim

namespace CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (callsClosedCheck CalledExternals DefinedFunctions)

/--
**A returning run of a function of a call-closed list at the generated runtime is one at every
runtime that meets the helper contracts at the external functions the bodies call.** If
`callsClosedCheck program functions` holds, the definition names of `program` are distinct and
`runtime` meets the helper contracts of `GeneratedRuntime _ program ids` at
`CalledExternals program functions` (`IncludesOn`), a run of the call of a function of
`DefinedFunctions program functions` from `stop` that returns at `GeneratedRuntime runtime program
ids` is a run at `runtime` (`Steps.of_includesOn_returning`, through
`externalCallsClosed_of_callsClosedCheck`). For every program, list of identifiers, runtime
interface and identifier set.
-/
theorem Steps.of_callsClosedCheck {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {functions : List Clight.Ident}
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (check : callsClosedCheck program functions = true)
    (includes : IncludesOn (CalledExternals program functions) runtime program ids)
    {function : Clight.Function} (member : DefinedFunctions program functions function)
    {arguments : List Value} {initialMemory : Memory.State} {traces : List runtime.Trace}
    {value : Value} {finalMemory : Memory.State}
    (steps :
      ClightSemantics.Steps (clightModel program (GeneratedRuntime runtime program ids))
        (Laws.Clight1FunctionEntry program (GeneratedRuntime runtime program ids))
        (.calling (.internal function) arguments .stop initialMemory) traces
        (.returning value .stop finalMemory)) :
    ClightSemantics.Steps (clightModel program runtime) (Laws.Clight1FunctionEntry program runtime)
      (.calling (.internal function) arguments .stop initialMemory) traces
      (.returning value .stop finalMemory) :=
  Steps.of_includesOn_returning includes
    (ClightSemantics.ExternalCallsState.steps_externalIn
      (Source.Claim.externalCallsClosed_of_callsClosedCheck namesNodup check)
      (.internal (.calling member rfl))) steps

end CertiLean.CompCert.V318.Concrete.Runtime.GeneratedRuntime
