/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Arguments

/-!
# The present arguments of a call

The emitter drops the arguments of a call at the parameters that a predicate `drop` marks
(`Direct.filterArguments drop`): the void and erased ones of a standard extern
(`DroppedParameter`). `presentEntries drop parameters entries` keeps the entries at the
parameters that `drop` does not mark; `filterArguments_eq_present` says that the emitter's filter
is `presentEntries`, and `EvalArgs.present`, `every_presentEntries` and `mapM_presentEntries` that
the source evaluation, `Every` and the emission of a list keep the present entries;
`presentEntries_of_present` gives them when no parameter is dropped; `nonvoidEntries` is
`presentEntries` at the void test, the arguments of an ordinary call; `presentEntries_eq_presentBy`
says that they are the entries at the `false` places of the mask of the dropped parameters
(`presentBy`), `presentBy_eq_self` that a mask that marks nothing keeps every entry, and
`presentBy_prefix` that a mask that drops exactly the first `n` keeps the entries after the first
`n`.
`PresentLetTarget drop` is the call side of a `let` whose callee, a function definition of the
assembled program, is called on the arguments at the parameters that `drop` does not mark: the
`let` call route (`LocatedEntryRelation.exists_presentLetCall`,
`LocatedRecursiveWith.presentCallLetAt_of_lowering`, `Call/Let.lean`) is proved once at it, for
every `drop`; a callee that drops no parameter is its instance at `parameters := []`, at which
`presentEntries` keeps every entry.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC

/-- The parameters that the emitter of a standard extern drops from a call
(`Direct.filterArguments`): the void and erased ones. -/
def DroppedParameter (parameter : Param .impure) : Bool :=
  parameter.type.isVoid || parameter.type.isErased

/-- The entries at the parameters of `parameters` that `drop` does not mark, followed by the
entries past the end of `parameters`: `presentEntries drop [] entries` is `entries`, the arguments
of a callee that drops no parameter. -/
def presentEntries {α : Type} (drop : Param .impure → Bool) :
    List (Param .impure) → List α → List α
  | [], entries => entries
  | _ :: _, [] => []
  | parameter :: parameters, entry :: entries =>
      if drop parameter then presentEntries drop parameters entries
      else entry :: presentEntries drop parameters entries

/-- The source evaluation of the arguments keeps the present ones. -/
theorem EvalArgs.present {model : RuntimeModel} {state : model.State}
    {arguments : List (Arg .impure)} {values : List model.Value}
    (evaluation : EvalArgs model state arguments values) :
    ∀ (drop : Param .impure → Bool) (parameters : List (Param .impure)),
      EvalArgs model state (presentEntries drop parameters arguments)
        (presentEntries drop parameters values) := by
  induction evaluation with
  | nil => intro drop parameters; cases parameters <;> exact .nil
  | cons head tail ih =>
      intro drop parameters
      cases parameters with
      | nil => exact .cons head tail
      | cons parameter parameters =>
          by_cases dropped : drop parameter = true
          · simpa [presentEntries, dropped] using ih drop parameters
          · simp only [Bool.not_eq_true] at dropped
            simpa [presentEntries, dropped] using EvalArgs.cons head (ih drop parameters)

/-- `Every` keeps the present entries. -/
theorem every_presentEntries {α : Type} {predicate : α → Prop} {drop : Param .impure → Bool} :
    ∀ {parameters : List (Param .impure)} {entries : List α}, Every predicate entries →
      Every predicate (presentEntries drop parameters entries)
  | [], _, every => every
  | _ :: _, [], _ => by simp [presentEntries, Every]
  | parameter :: parameters, _ :: _, ⟨head, tail⟩ => by
      have ih := every_presentEntries (drop := drop) (parameters := parameters) tail
      by_cases dropped : drop parameter = true
      · simpa [presentEntries, dropped] using ih
      · simp only [Bool.not_eq_true] at dropped
        simp only [presentEntries, dropped, Bool.false_eq_true, ↓reduceIte]
        exact ⟨head, ih⟩

/-- The emitter's filter at `drop` is `presentEntries drop` at arguments of the length of the
parameters. -/
theorem filterArguments_eq_present {drop : Param .impure → Bool}
    {parameters : List (Param .impure)} {arguments : List Surface.Expr}
    (length : parameters.length = arguments.length) :
    Direct.filterArguments drop parameters arguments =
      .ok (presentEntries drop parameters arguments) := by
  have kept : ∀ (parameters : List (Param .impure)) (arguments : List Surface.Expr),
      parameters.length = arguments.length →
      (parameters.zip arguments).filterMap
          (fun (parameter, argument) =>
            if drop parameter then none else some argument) =
        presentEntries drop parameters arguments := by
    intro parameters
    induction parameters with
    | nil =>
        intro arguments length
        cases arguments with
        | nil => rfl
        | cons _ _ => simp at length
    | cons parameter parameters ih =>
        intro arguments length
        cases arguments with
        | nil => simp at length
        | cons argument arguments =>
            have tail := ih arguments (by simpa using length)
            by_cases dropped : drop parameter = true <;>
              simp [presentEntries, dropped, tail]
  simp [Direct.filterArguments, length, kept parameters arguments length]
  rfl

/-- The emission of the present entries of a list is the present entries of its emission. -/
theorem mapM_presentEntries {ε α β : Type} {f : α → Except ε β} {drop : Param .impure → Bool} :
    ∀ {parameters : List (Param .impure)} {entries : List α} {results : List β},
      entries.mapM f = .ok results →
        (presentEntries drop parameters entries).mapM f =
          .ok (presentEntries drop parameters results)
  | [], _, _, h => h
  | _ :: _, [], results, h => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl
  | parameter :: parameters, entry :: entries, results, h => by
      obtain ⟨b, bs, rfl, hf, hr⟩ := EmitC.Readiness.mapM_cons_ok h
      have ih := mapM_presentEntries (drop := drop) (parameters := parameters) hr
      by_cases dropped : drop parameter = true
      · simpa [presentEntries, dropped] using ih
      · simp only [Bool.not_eq_true] at dropped
        simp only [presentEntries, dropped, Bool.false_eq_true, ↓reduceIte]
        exact EmitC.Readiness.mapM_cons_of_ok hf ih

/-- `presentEntries drop` keeps every entry when `drop` marks no parameter. -/
theorem presentEntries_of_present {α : Type} {drop : Param .impure → Bool} :
    ∀ {parameters : List (Param .impure)} {entries : List α},
      (∀ parameter ∈ parameters, drop parameter = false) →
      presentEntries drop parameters entries = entries
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | parameter :: parameters, entry :: entries, present => by
      simp only [presentEntries, present parameter List.mem_cons_self, Bool.false_eq_true,
        ↓reduceIte]
      rw [presentEntries_of_present (drop := drop) fun other member =>
        present other (List.mem_cons_of_mem parameter member)]

/--
The entries at the parameters of `parameters` that are not of the void type `lcVoid`, followed by
the entries past the end of `parameters`: the arguments of a call of a declaration that its C
definition takes, which has no void parameter (`emitDefinitionParameters`), and that the emitter
passes to an ordinary call (`Direct.filterArguments` at the void test).
-/
abbrev nonvoidEntries {α : Type} (parameters : List (Param .impure)) (entries : List α) : List α :=
  presentEntries (fun parameter => parameter.type.isVoid) parameters entries

/-- Without a void parameter, `nonvoidEntries` keeps every entry. -/
theorem nonvoidEntries_of_nonvoid {α : Type} {parameters : List (Param .impure)}
    {entries : List α} (nonvoid : ∀ parameter ∈ parameters, parameter.type.isVoid = false) :
    nonvoidEntries parameters entries = entries :=
  presentEntries_of_present nonvoid

/-- Without a void parameter, the parameters that are not void are all the parameters. -/
theorem filter_nonvoid_of_nonvoid {parameters : List (Param .impure)}
    (nonvoid : ∀ parameter ∈ parameters, parameter.type.isVoid = false) :
    (parameters.filter fun parameter => !parameter.type.isVoid) = parameters :=
  List.filter_eq_self.2 fun parameter member => by simp [nonvoid parameter member]

/--
For a list of entries of the length of `parameters`, `nonvoidEntries` has one entry per parameter
that is not void.
-/
theorem length_nonvoidEntries {α : Type} {parameters : List (Param .impure)}
    {entries : List α} (length : parameters.length = entries.length) :
    (nonvoidEntries parameters entries).length =
      (parameters.filter fun parameter => !parameter.type.isVoid).length := by
  induction parameters generalizing entries with
  | nil =>
      cases entries with
      | nil => rfl
      | cons _ _ => simp at length
  | cons parameter parameters ih =>
      cases entries with
      | nil => simp at length
      | cons entry entries =>
          have := ih (entries := entries) (by simpa using length)
          cases h : parameter.type.isVoid <;> simp_all [nonvoidEntries, presentEntries]

/-- `nonvoidEntries` of a cons: the head entry is kept exactly when its parameter is not void. -/
theorem nonvoidEntries_cons {α : Type} (parameter : Param .impure)
    (parameters : List (Param .impure)) (entry : α) (entries : List α) :
    nonvoidEntries (parameter :: parameters) (entry :: entries) =
      if parameter.type.isVoid then nonvoidEntries parameters entries
      else entry :: nonvoidEntries parameters entries :=
  rfl

/-- The entries of `entries` at the `false` places of the mask `dropped`, followed by the entries
past the end of the mask: `presentBy [] entries` is `entries`. -/
def presentBy {α : Type} : List Bool → List α → List α
  | [], entries => entries
  | _ :: _, [] => []
  | drop :: dropped, entry :: entries =>
      if drop then presentBy dropped entries else entry :: presentBy dropped entries

/-- `presentEntries drop` is `presentBy` at the mask of the parameters that `drop` marks, for
every list of parameters and every list of entries. -/
theorem presentEntries_eq_presentBy {α : Type} {drop : Param .impure → Bool} :
    ∀ (parameters : List (Param .impure)) (entries : List α),
      presentEntries drop parameters entries = presentBy (parameters.map drop) entries
  | [], _ => rfl
  | _ :: _, [] => rfl
  | parameter :: parameters, entry :: entries => by
      simp only [presentEntries, List.map_cons, presentBy,
        presentEntries_eq_presentBy (drop := drop) parameters entries]

/-- A mask that marks nothing keeps every entry. -/
theorem presentBy_eq_self {α : Type} :
    ∀ {dropped : List Bool} (_kept : ∀ drop ∈ dropped, drop = false) (entries : List α),
      presentBy dropped entries = entries
  | [], _, _ | _ :: _, _, [] => rfl
  | _ :: _, kept, entry :: entries => by
      obtain ⟨rfl, rest⟩ := List.forall_mem_cons.mp kept
      exact congrArg (entry :: ·) (presentBy_eq_self rest entries)

/-- At a mask of `n` drops and then `k` keeps, `presentBy` drops the first `n` entries, as at the
erased type parameter of `Array.mkEmpty` or `Array.push` (`n = 1`) or at a callee that drops none
(`n = 0`), for every list of entries. -/
theorem presentBy_prefix {α : Type} :
    ∀ (n k : Nat) (entries : List α),
      presentBy (List.replicate n true ++ List.replicate k false) entries = entries.drop n
  | 0, 0, _ => rfl
  | 0, _ + 1, [] => rfl
  | 0, k + 1, entry :: entries => by
      have tail := presentBy_prefix 0 k entries
      simp only [List.replicate_zero, List.nil_append, List.drop_zero] at tail ⊢
      simp [List.replicate_succ, presentBy, tail]
  | _ + 1, _, [] => rfl
  | n + 1, k, _ :: entries => by
      simpa [List.replicate_succ, presentBy] using presentBy_prefix n k entries

/-- `PresentLetTarget drop program directContext caller declaration` is a `FundefLetTarget` whose
callee is called on the arguments at the parameters `parameters` that `drop` does not mark
(`presentEntries drop`): the argument types `argumentTypes` are those of the present arguments.
The call of a standard extern with erased parameters is its instance at `DroppedParameter`, and
`FundefLetTarget.toPresent` its instance at a callee that drops no parameter. -/
structure PresentLetTarget (drop : Param .impure → Bool) (program : CheckedProgram)
    (directContext : Direct.Context)
    (caller : Clight.Function) (declaration : LetDecl .impure) : Type where
  name : Name
  arguments : Array (Arg .impure)
  value_eq : declaration.value = .fap name arguments
  parameters : List (Param .impure)
  identifier : Clight.Ident
  fundef : Clight.Fundef
  parameterTypes : List Clight.CType
  resultType : Clight.CType
  convention : Clight.CallingConvention
  fundefTyped : ClightSemantics.fundefType fundef = .function parameterTypes resultType convention
  member : (identifier, .function fundef) ∈ program.input.definitions
  definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup
  identifierAbsent : identifier ∉ (caller.parameters ++ caller.variables).map Prod.fst
  argumentTypes :
    CallArgumentTypes directContext (presentEntries drop parameters arguments.toList) parameterTypes
  resultSurfaceType : Surface.CType
  resultEmission : Direct.ofImpureType declaration.type = .ok resultSurfaceType
  resultTranslation :
    ToClight.ofType LP64ClightContext.context resultSurfaceType = .ok resultType

end CertiLean.CompCert.V318.Concrete.Runtime
