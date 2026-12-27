/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Line

import all Lean.Compiler.LCNF.Basic

/-!
# The bodies of the line route after partial applications

A body of the line route (`LineReady`) creates no partial application. `PapLineReady globals
bound code` admits, before such a body, a chain of increments and single decrements of
bound variables, of `let`s of the line route and of `let`s of partial applications
`let x := pap g y₁ … yₙ` of functions whose arity in `globals` is above `n`, with bound arguments.
Three of its four facts of the generated callee are those of `LineReady` for the rest and its
`let`s and those of `ProjectedLineReady` for the leading partial applications
(`emitJoinPoints_eq`, `localPartialApplicationsReady` under `ProjectedLineReady.localCheck`,
`codeReady`), and its self calls pass `selfCallsCheck` as on the line route; the readiness of its
partial applications in the Clight model comes from the certificate of the C file
(`Input.partialApplicationsReadyAt`), so the generated callee `Input.PapLineCalleeReady.callee` is
`CalleeEntryReady.callee` at the programs with the input of the certified one (`SameInput`).

The route also takes a tree of `cases` blocks on variables of `bound` whose leaves are such bodies
(`PapCasesReady`, tested by `papCasesCheck`), with the same three facts; its function-local test
`casesLocalCheck` runs `ProjectedLineReady.localCheck` on every leaf.

`Input.papLineCalleeCheck` is the test of the route and `Input.of_papLineCalleeCheck` its
soundness.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

namespace Closing

variable {globals : GlobalInfo}

/--
A body of the line route (`LineReady`) after a chain of increments of variables of `bound`, of
single decrements of variables of `bound`, of `let`s of fresh variables bound to partial
applications `pap g y₁ … yₙ` of functions `g` whose arity in `globals` is above `n`, with
arguments in `bound`, and of `let`s of the line route (`lineValueCheck`); each `let` adds its
variable to `bound`.
-/
inductive PapLineReady (globals : GlobalInfo) :
    List FVarId → Code .impure → Prop where
  | line {bound : List FVarId} {code : Code .impure}
      (ready : LineReady globals bound code) :
      PapLineReady globals bound code
  | partialApplication {bound : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
      {functionName : Name} {arguments : Array (Arg .impure)}
      (fresh : bound.contains declaration.fvarId = false)
      (value : declaration.value = .pap functionName arguments)
      (arity : ∃ n, globals.functionArity functionName = some n ∧ arguments.size < n)
      (read : argumentsCheck bound arguments = true)
      (nextReady : PapLineReady globals (declaration.fvarId :: bound) next) :
      PapLineReady globals bound (.let declaration next)
  | increment {bound : List FVarId} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {next : Code .impure} (member : fvarId ∈ bound)
      (nextReady : PapLineReady globals bound next) :
      PapLineReady globals bound (.inc fvarId count check persistent next)
  | letDecl {bound : List FVarId} {declaration : LetDecl .impure} {next : Code .impure}
      (fresh : bound.contains declaration.fvarId = false)
      (value : lineValueCheck globals bound declaration.type declaration.value = true)
      (nextReady : PapLineReady globals (declaration.fvarId :: bound) next) :
      PapLineReady globals bound (.let declaration next)
  | decrement {bound : List FVarId} {fvarId : FVarId} {count : Nat} {check persistent : Bool}
      {objects : Option Nat} {next : Code .impure} (member : fvarId ∈ bound)
      (count_eq : count = 1)
      (nextReady : PapLineReady globals bound next) :
      PapLineReady globals bound (.dec fvarId count check persistent objects next)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

/-- Whether a body is a body of the line route after increments, single decrements, `let`s of the
line route and partial applications reading the variables of `bound` (`PapLineReady`), the
variables compared by the UTF-8 bytes of their names (`EmitC.Utf8.FVarId.bytesBEq`). -/
def papLineCheck (globals : GlobalInfo) : List FVarId → Code .impure → Bool
  | bound, .let declaration next =>
      match declaration.value with
      | .pap functionName arguments =>
          !bound.contains declaration.fvarId &&
            (match globals.functionArity functionName with
              | some arity => decide (arguments.size < arity)
              | none => false) &&
            argumentsCheck bound arguments &&
            papLineCheck globals (declaration.fvarId :: bound) next
      | _ =>
          !bound.contains declaration.fvarId &&
            lineValueCheck globals bound declaration.type declaration.value &&
            papLineCheck globals (declaration.fvarId :: bound) next
  | bound, .inc fvarId _ _ _ next =>
      bound.contains fvarId && papLineCheck globals bound next
  | bound, .dec fvarId count _ _ _ next =>
      bound.contains fvarId && decide (count = 1) && papLineCheck globals bound next
  | bound, code => lineCheck globals bound code

end ByteComparisons

/-- `papLineCheck` is sound. -/
theorem PapLineReady.of_papLineCheck :
    ∀ {bound : List FVarId} {code : Code .impure}, papLineCheck globals bound code = true →
      PapLineReady globals bound code
  | _, .let declaration next, checked => by
      unfold papLineCheck at checked
      split at checked
      · next functionName arguments value =>
          simp only [EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true, Bool.not_eq_true']
            at checked
          obtain ⟨⟨⟨fresh, arity⟩, read⟩, rest⟩ := checked
          refine .partialApplication fresh value ?_ read (PapLineReady.of_papLineCheck rest)
          split at arity
          · next n found => exact ⟨n, found, of_decide_eq_true arity⟩
          · cases arity
      · simp only [EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true, Bool.not_eq_true']
          at checked
        obtain ⟨⟨fresh, value⟩, rest⟩ := checked
        exact .letDecl fresh value (PapLineReady.of_papLineCheck rest)
  | _, .inc .., checked => by
      simp only [papLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true] at checked
      exact .increment (List.contains_iff_mem.mp checked.1) (PapLineReady.of_papLineCheck checked.2)
  | _, .dec .., checked => by
      simp only [papLineCheck, EmitC.Utf8.FVarId.contains_bytesBEq, Bool.and_eq_true,
        decide_eq_true_eq] at checked
      exact .decrement (List.contains_iff_mem.mp checked.1.1) checked.1.2
        (PapLineReady.of_papLineCheck checked.2)
  | _, .return _, checked | _, .unreach _, checked | _, .cases _, checked
  | _, .sset .., checked | _, .fun .., checked | _, .jp .., checked
  | _, .jmp .., checked | _, .oset .., checked | _, .uset .., checked
  | _, .setTag .., checked | _, .del .., checked =>
      .line (LineReady.of_lineCheck (by simpa only [papLineCheck] using checked))

namespace PapLineReady

variable {bound : List FVarId} {code : Code .impure}

/-- A body of the route emits no join point. -/
theorem emitJoinPoints_eq {context : Direct.Context}
    (ready : PapLineReady globals bound code) :
    Direct.emitJoinPoints context code = .ok [] := by
  induction ready with
  | line ready => exact ready.emitJoinPoints_eq
  | partialApplication _ _ _ _ _ nextJoins | increment _ _ nextJoins | letDecl _ _ _ nextJoins
  | decrement _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

/-- A body of the route whose leading partial applications pass `ProjectedLineReady.localCheck`
meets the function-local partial-application obligations of the Clight function `function`. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    (ready : PapLineReady globals bound code) :
    ProjectedLineReady.localCheck directContext clightContext function code = true →
      Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
        clightContext function code) := by
  induction ready with
  | line ready => exact fun _ => ready.localPartialApplicationsReady
  | partialApplication _ value _ _ _ next =>
      intro checked
      simp only [ProjectedLineReady.localCheck, Bool.and_eq_true] at checked
      obtain ⟨entry, restChecked⟩ := checked
      obtain ⟨rest⟩ := next restChecked
      rw [value] at entry
      dsimp only at entry
      split at entry
      · next info emission =>
          split at entry
          · next identifier resolution =>
              exact ⟨.letDecl (by
                rw [value]
                exact ⟨info, emission, identifier, resolution, of_decide_eq_true entry⟩) rest⟩
          · cases entry
      · cases entry
  | increment _ _ next =>
      intro checked
      obtain ⟨rest⟩ := next (by simpa only [ProjectedLineReady.localCheck] using checked)
      exact ⟨.increment rest⟩
  | letDecl _ value _ next =>
      intro checked
      simp only [ProjectedLineReady.localCheck, Bool.and_eq_true] at checked
      obtain ⟨rest⟩ := next checked.2
      exact ⟨.letDecl (localPartialApplicationReady_of_lineValueCheck value) rest⟩
  | decrement _ _ _ next =>
      intro checked
      obtain ⟨rest⟩ := next (by simpa only [ProjectedLineReady.localCheck] using checked)
      exact ⟨.decrement rest⟩

/-- A body of the route is ready for the compiler in every scope whose used variables are in
`bound` and that has the variables of `bound`. -/
theorem codeReady (ready : PapLineReady globals bound code) :
    ∀ {scope : Scope}, (∀ fvarId, scope.used fvarId → fvarId ∈ bound) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      CodeReady globals RuntimeLimits.lean64 scope code := by
  induction ready with
  | line ready => exact ready.codeReady
  | partialApplication fresh value arity read _ next =>
      intro scope used variables
      obtain ⟨n, found, below⟩ := arity
      exact codeReady_let_of_next
        (by
          rw [value]
          refine ⟨?_, argsReady_of_argumentsCheck variables read⟩
          rw [found]
          exact below)
        used variables fresh fun used variables => next used variables
  | increment member _ next =>
      intro scope used variables
      exact .increment (variables _ member) (next used variables)
  | letDecl fresh value _ next =>
      intro scope used variables
      exact codeReady_let_of_next (letReady_of_lineValueCheck variables value) used variables
        fresh fun used variables => next used variables
  | decrement member count_eq _ next =>
      intro scope used variables
      exact .decrement (variables _ member) count_eq (next used variables)

end PapLineReady

/-! ## A tree of `cases` blocks before partial applications -/

/--
A body of `PapLineReady`, or a `cases` block on a variable of `bound` whose tags are within the
limits (`CasesReady`), whose alternatives name constructors within the limits
`RuntimeLimits.lean64` or are defaults, and whose arms are again such bodies: a tree of `cases`
blocks whose leaves are bodies of the line route after partial applications.
-/
inductive PapCasesReady (globals : GlobalInfo) :
    List FVarId → Code .impure → Prop where
  | line {bound : List FVarId} {code : Code .impure}
      (ready : PapLineReady globals bound code) :
      PapCasesReady globals bound code
  | cases {bound : List FVarId} {cases : Cases .impure}
      (discriminant : cases.discr ∈ bound)
      (tags : CasesReady globals cases)
      (constructorsReady : ∀ alternative ∈ cases.alts.toList, ∀ info,
        AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info)
      (arms : ∀ alternative ∈ cases.alts.toList,
        PapCasesReady globals bound alternative.getCode) :
      PapCasesReady globals bound (.cases cases)

section ByteComparisons

attribute [local instance high] EmitC.Utf8.FVarId.bytesBEq

mutual

/-- Whether a body is a tree of `cases` blocks on variables of `bound` whose leaves pass
`papLineCheck` (`PapCasesReady`), the variables compared by the UTF-8 bytes of their names
(`EmitC.Utf8.FVarId.bytesBEq`). -/
def papCasesCheck (globals : GlobalInfo) : List FVarId → Code .impure → Bool
  | bound, .cases (.mk typeName resultType discriminant alternatives) =>
      bound.contains discriminant &&
        casesCheck globals (.mk typeName resultType discriminant alternatives) &&
        papCasesCheckAlternatives globals bound alternatives
  | bound, code => papLineCheck globals bound code

/-- Whether every alternative passes `papCasesCheckAlternative`. -/
def papCasesCheckAlternatives (globals : GlobalInfo) (bound : List FVarId) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ => papCasesCheckAlternativeList globals bound alternatives

/-- Whether every alternative of a list passes `papCasesCheckAlternative`. -/
def papCasesCheckAlternativeList (globals : GlobalInfo) (bound : List FVarId) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      papCasesCheckAlternative globals bound alternative &&
        papCasesCheckAlternativeList globals bound alternatives

/-- Whether an alternative names a constructor within the limits (`ctorCheck`), or is a default,
and its arm passes `papCasesCheck`. -/
def papCasesCheckAlternative (globals : GlobalInfo) (bound : List FVarId) :
    Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt info code _ => ctorCheck info && papCasesCheck globals bound code
  | .default code => papCasesCheck globals bound code

end

end ByteComparisons

mutual

/-- `papCasesCheck` is sound. -/
theorem PapCasesReady.of_papCasesCheck :
    ∀ {bound : List FVarId} {code : Code .impure}, papCasesCheck globals bound code = true →
      PapCasesReady globals bound code
  | _, .cases (.mk typeName resultType discriminant ⟨alternatives⟩), checked => by
      simp only [papCasesCheck, papCasesCheckAlternatives, EmitC.Utf8.FVarId.contains_bytesBEq,
        Bool.and_eq_true] at checked
      obtain ⟨⟨discriminantBound, tags⟩, armsChecked⟩ := checked
      have arms := PapCasesReady.of_papCasesCheckAlternativeList armsChecked
      exact .cases (List.contains_iff_mem.mp discriminantBound) (casesReady_of_casesCheck tags)
        (fun alternative member => (arms alternative member).1)
        (fun alternative member => (arms alternative member).2)
  | _, .let .., checked | _, .inc .., checked | _, .dec .., checked
  | _, .return _, checked | _, .unreach _, checked
  | _, .sset .., checked | _, .fun .., checked | _, .jp .., checked
  | _, .jmp .., checked | _, .oset .., checked | _, .uset .., checked
  | _, .setTag .., checked | _, .del .., checked =>
      .line (PapLineReady.of_papLineCheck (by simpa only [papCasesCheck] using checked))

/-- Every alternative of a list that passes `papCasesCheckAlternativeList` names a constructor
within the limits, if any, and its arm is a body of `PapCasesReady`. -/
theorem PapCasesReady.of_papCasesCheckAlternativeList {bound : List FVarId} :
    ∀ {alternatives : List (Alt .impure)},
      papCasesCheckAlternativeList globals bound alternatives = true →
        ∀ alternative ∈ alternatives,
          (∀ info, AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info) ∧
            PapCasesReady globals bound alternative.getCode
  | [], _ => fun _ member => nomatch member
  | _ :: _, checked => by
      simp only [papCasesCheckAlternativeList, Bool.and_eq_true] at checked
      have headReady := PapCasesReady.of_papCasesCheckAlternative checked.1
      have tailReady := PapCasesReady.of_papCasesCheckAlternativeList checked.2
      intro alternative member
      rcases List.mem_cons.mp member with rfl | member
      · exact headReady
      · exact tailReady alternative member

/-- An alternative that passes `papCasesCheckAlternative` names a constructor within the limits,
if any, and its arm is a body of `PapCasesReady`. -/
theorem PapCasesReady.of_papCasesCheckAlternative {bound : List FVarId} :
    ∀ {alternative : Alt .impure},
      papCasesCheckAlternative globals bound alternative = true →
      (∀ info, AltConstructor alternative = some info → CtorReady RuntimeLimits.lean64 info) ∧
        PapCasesReady globals bound alternative.getCode
  | .alt .., checked => by simp [papCasesCheckAlternative] at checked
  | .ctorAlt _ code _, checked => by
      simp only [papCasesCheckAlternative, Bool.and_eq_true] at checked
      exact ⟨fun _ named => by cases named; exact ctorReady_of_ctorCheck checked.1,
        PapCasesReady.of_papCasesCheck (code := code) checked.2⟩
  | .default code, checked =>
      ⟨fun _ named => (nomatch named), PapCasesReady.of_papCasesCheck (code := code) checked⟩

end

mutual

/-- Whether every leaf of the tree of `cases` blocks of a body passes
`ProjectedLineReady.localCheck`: the function-local test of the partial applications of a body of
`PapCasesReady`. -/
def casesLocalCheck (directContext : Direct.Context) (clightContext : ToClight.Context)
    (function : Clight.Function) : Code .impure → Bool
  | .cases (.mk _ _ _ alternatives) =>
      casesLocalCheckAlternatives directContext clightContext function alternatives
  | code => ProjectedLineReady.localCheck directContext clightContext function code

/-- Whether every alternative passes `casesLocalCheckAlternative`. -/
def casesLocalCheckAlternatives (directContext : Direct.Context)
    (clightContext : ToClight.Context) (function : Clight.Function) :
    Array (Alt .impure) → Bool
  | ⟨alternatives⟩ =>
      casesLocalCheckAlternativeList directContext clightContext function alternatives

/-- Whether every alternative of a list passes `casesLocalCheckAlternative`. -/
def casesLocalCheckAlternativeList (directContext : Direct.Context)
    (clightContext : ToClight.Context) (function : Clight.Function) : List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      casesLocalCheckAlternative directContext clightContext function alternative &&
        casesLocalCheckAlternativeList directContext clightContext function alternatives

/-- Whether the arm of an alternative passes `casesLocalCheck`. -/
def casesLocalCheckAlternative (directContext : Direct.Context)
    (clightContext : ToClight.Context) (function : Clight.Function) : Alt .impure → Bool
  | .alt .. => false
  | .ctorAlt _ code _ => casesLocalCheck directContext clightContext function code
  | .default code => casesLocalCheck directContext clightContext function code

end

section CasesLocal

variable {directContext : Direct.Context} {clightContext : ToClight.Context}
  {function : Clight.Function}

/-- The arm of every alternative of a `cases` block that passes `casesLocalCheck` passes
`casesLocalCheck`. -/
theorem casesLocalCheck_cases_mem {cases : Cases .impure}
    (checked : casesLocalCheck directContext clightContext function (.cases cases) = true) :
    ∀ alternative ∈ cases.alts.toList,
      casesLocalCheck directContext clightContext function alternative.getCode = true := by
  obtain ⟨_, _, _, ⟨alternatives⟩⟩ := cases
  simp only [casesLocalCheck, casesLocalCheckAlternatives] at checked
  intro alternative member
  induction alternatives with
  | nil => nomatch member
  | cons head tail tailMem =>
      simp only [casesLocalCheckAlternativeList, Bool.and_eq_true] at checked
      rcases List.mem_cons.mp member with rfl | member
      · cases alternative with
        | alt _ _ _ pure => cases pure
        | ctorAlt _ code _ | default code =>
            simpa only [casesLocalCheckAlternative, Alt.getCode] using checked.1
      · exact tailMem checked.2 member

/-- A body that passes `casesLocalCheck` passes `ProjectedLineReady.localCheck`, which holds at
every `cases` block. -/
theorem localCheck_of_casesLocalCheck :
    ∀ {code : Code .impure}, casesLocalCheck directContext clightContext function code = true →
      ProjectedLineReady.localCheck directContext clightContext function code = true
  | .cases _, _ => by simp only [ProjectedLineReady.localCheck]
  | .let .., checked | .inc .., checked | .dec .., checked
  | .return _, checked | .unreach _, checked
  | .sset .., checked | .fun .., checked | .jp .., checked
  | .jmp .., checked | .oset .., checked | .uset .., checked
  | .setTag .., checked | .del .., checked => by simpa only [casesLocalCheck] using checked

end CasesLocal

namespace PapCasesReady

variable {bound : List FVarId} {code : Code .impure}

/-- A body of `PapCasesReady` emits no join point. -/
theorem emitJoinPoints_eq {context : Direct.Context}
    (ready : PapCasesReady globals bound code) :
    Direct.emitJoinPoints context code = .ok [] := by
  cases ready with
  | line ready => exact ready.emitJoinPoints_eq
  | cases => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

/-- A body of `PapCasesReady` that passes `casesLocalCheck` meets the function-local
partial-application obligations of the Clight function `function`. -/
theorem localPartialApplicationsReady {directContext : Direct.Context}
    {clightContext : ToClight.Context} {function : Clight.Function}
    (ready : PapCasesReady globals bound code) :
    casesLocalCheck directContext clightContext function code = true →
      Nonempty (PartialApplicationLocalReadiness.CodeReady directContext
        clightContext function code) := by
  induction ready with
  | line ready =>
      exact fun checked => ready.localPartialApplicationsReady (localCheck_of_casesLocalCheck checked)
  | cases _ _ _ _ arms =>
      intro checked
      have armsLocal := casesLocalCheck_cases_mem checked
      obtain ⟨alternatives⟩ := CasesLineReady.altsLocalPartialApplicationsReady
        fun alternative member => arms alternative member (armsLocal alternative member)
      exact ⟨.cases alternatives⟩

/-- A body of `PapCasesReady` is ready for the compiler in every scope whose used variables are
in `bound` and that has the variables of `bound`. -/
theorem codeReady (ready : PapCasesReady globals bound code) :
    ∀ {scope : Scope}, (∀ fvarId, scope.used fvarId → fvarId ∈ bound) →
      (∀ fvarId ∈ bound, scope.variables fvarId) →
      CodeReady globals RuntimeLimits.lean64 scope code := by
  induction ready with
  | line ready => exact ready.codeReady
  | cases discriminant tags constructorsReady _ arms =>
      intro scope used variables
      refine .cases (variables _ discriminant) tags fun alternative member => ?_
      have arm := arms alternative member used variables
      cases alternative with
      | alt _ _ _ pure => cases pure
      | ctorAlt info =>
          exact .constructor (constructorsReady _ member info rfl) arm
      | default => exact .default arm

end PapCasesReady

/-! ## The route of the validator -/

namespace Input

variable (input : Input)

/--
The test of the line route after partial applications: `lineCalleeCheck` with `papCasesCheck` in
place of `lineCheck`, and the function-local test `casesLocalCheck` of the leading partial
applications of the leaves of the tree of `cases` blocks in the Clight function
`input.lowered.function`.
-/
def papLineCalleeCheck : Bool :=
  input.isCode &&
    papCasesCheck (lineGlobals input.directContext input.code) (input.cParameters.map (·.fvarId))
      input.code &&
    casesLocalCheck input.directContext LP64ClightContext.context
      input.lowered.function input.code &&
    selfCallsCheck input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code &&
    input.functionCheck && input.calleeEntryCheck && input.namesCheck && input.localNamesCheck &&
    input.externNameCheck

/--
The facts the generated callee of the declaration needs on the line route after partial
applications: the entry facts of the callee route (`CalleeEntryReady`), a body `PapCasesReady` from
the parameters that are not void (`cParameters`) with the globals
`lineGlobals input.directContext input.code`, the leading partial applications of whose leaves
pass `ProjectedLineReady.localCheck` (`casesLocalCheck`) and whose self calls have arguments ready
for the parameters of the current function of the emitter context.
-/
structure PapLineCalleeReady : Prop extends input.CalleeEntryReady where
  body :
    PapCasesReady (lineGlobals input.directContext input.code) (input.cParameters.map (·.fvarId))
      input.code
  localReady :
    casesLocalCheck input.directContext LP64ClightContext.context
      input.lowered.function input.code = true
  selfCalls :
    Readiness.CodeSelfCallsReady input.directContext.currentFunction
      input.directContext.currentParameters.toList input.code

/-- `papLineCalleeCheck` is sound. -/
theorem of_papLineCalleeCheck (checked : input.papLineCalleeCheck = true) :
    input.PapLineCalleeReady := by
  simp only [papLineCalleeCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨isCode, line⟩, localReady⟩, selfCalls⟩, function⟩, entry⟩, names⟩, localNames⟩,
    externName⟩ := checked
  exact {
    toCalleeEntryReady :=
      of_calleeEntryChecks input isCode function entry names localNames externName
    body := PapCasesReady.of_papCasesCheck line
    localReady
    selfCalls := selfCallsReady_of_selfCallsCheck selfCalls }

/--
`of_papLineCalleeCheck` with the test run on the input with an evaluation equal to its own
(`withEvaluation`), whose source identifiers the certifier gives by their digits.
-/
theorem of_papLineCalleeCheck_of_evaluation_eq {evaluation : Evaluation}
    (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).papLineCalleeCheck = true) :
    input.PapLineCalleeReady := by
  have ready := of_papLineCalleeCheck _ checked
  rwa [withEvaluation_eq] at ready

variable {input}

/-- The facts of the body of an input on the line route after partial applications
(`PapLineCalleeReady`), with the globals `lineGlobals input.directContext input.code`. -/
def PapLineCalleeReady.calleeBody (ready : input.PapLineCalleeReady) : input.CalleeBody where
  joinPoints := ready.body.emitJoinPoints_eq
  selfCallsReady := ready.selfCalls
  localPartialApplicationsReady := ready.body.localPartialApplicationsReady ready.localReady
  globals := lineGlobals input.directContext input.code
  globalsCovered := contextCoversGlobals_lineGlobals _ _
  ready := by
    rw [← input.cParameters_eq]
    exact ready.body.codeReady (fun _ used => (Scope.addParams_used used).resolve_right id)
      (fun _ member => Scope.addParams_variables (.inl member))

/--
**The generated callee of a declaration on the line route after partial applications.**

For an input on the line route after partial applications (`PapLineCalleeReady`), the generated
callee `CalleeEntryReady.callee` of its entry facts and of the facts of its body
`PapLineCalleeReady.calleeBody`, for every checked program `program` with the input of
`input.program` (`SameInput`) and runtime interface `runtime`.
-/
noncomputable def PapLineCalleeReady.callee (ready : input.PapLineCalleeReady)
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : GeneratedCallee program runtime :=
  ready.toCalleeEntryReady.callee ready.calleeBody program runtime

end Input

end Closing

end CertiLean.EndToEnd
