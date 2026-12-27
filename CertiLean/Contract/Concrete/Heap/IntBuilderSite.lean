/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.DropsOnceModule
public import CertiLean.Simulation.Concrete.Heap.Int.BuilderTarget
public import CertiLean.Simulation.Concrete.Heap.RetainedApplication

/-!
# The call site of an arithmetic constructor builder

A `Site` splits a caller body around a `let` of a call of a builder: the `let`s before it
(`inputs`), the `call`, an optional checked release `dec y` of a temporary `temp` after it, and the
`body` after that, which `Retaining.split?` splits into the retained field projections `fields`
and the suffix `rest`.

* `find? name code` follows the chain of `let`s of `code` to the first one whose value is a full
  application of `name`, and splits what follows it. It does not compare `Site.code`, which
  rebuilds the code from the site, with `code`; `Site.callRun` takes that equation as a premise.
* `Site.drops`: the locals of the nonpersistent `dec`s of `rest` and the locals that its `let`s
  pass to calls of `P` (`countedDecIds`, `countedCallIds`).
* `Site.sourceCheck`: the Boolean checks of the source side: that the builder is neither a modeled
  extern (`Source.primNames`) nor in `reads`, of the builder body (`check`, with no nonpersistent
  `dec` and no local passed to a call of `P`), of the freshness of names, of the room for
  increments, of the inputs (`prefixCheck`), of the retained fields (`Retaining.check`) and of the
  suffix (`ContractLine.checkCountedWith`, `warmBigLets`).
* `Site.targetCheck`: the Boolean checks of the generated function: `checkBuilderInputs` for the
  inputs, `checkPresentCallAt` for the call, and `checkAtWith` with `Site.witness` for the
  continuation, with no holes. The caller need not be in the call table.
* `Site.returns`: the return-type readiness of `Site.code` passes to `rest`.
* `Site.continuationReady`: a passing check of the continuation gives the check of `body` and the
  readiness of the optional release.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.RuntimeRefinement
open CertiLean.EndToEnd

/-- A helper binding together with the inputs and field-retention steps
that surround it. The ordinary counted proof resumes at the suffix. -/
structure Site where
  inputs : List (LetDecl .impure)
  call : LetDecl .impure
  temp : Option FVarId
  body : Code .impure
  fields : List (LetDecl .impure × Bool)
  rest : Code .impure

/-- Recognize a helper by its name, allowing a checked release before the
field projections. The reconstructed code is not compared with the input here;
`Site.callRun` takes `callee.code = s.code` as a premise. -/
def find? (name : Name) : Code .impure → Option Site
  | .let d next =>
    if (match d.value with | .fap n _ => n == name | _ => false) then do
      let (temp, body) := match next with
        | .dec y 1 true false none body => (some y, body)
        | _ => (none, next)
      let (fields, rest) ← Retaining.split? d.fvarId body
      return ⟨[], d, temp, body, fields, rest⟩
    else (find? name next).map fun s => {s with inputs := d :: s.inputs}
  | _ => none

/-- Reconstruct the entry point of the checked call. -/
def Site.code (s : Site) : Code .impure :=
  s.inputs.foldr Code.let (.let s.call (continuation s.temp s.body))

/-- Only the locals consumed or passed by the tail require numeric proofs. -/
def Site.drops (s : Site) (P : List (Decl .impure)) :=
  countedDecIds s.rest ++ countedCallIds P s.rest

/-- The validator separates the borrowed input region from the numeric
region, so that a projected value never needs an unjustified type assumption. -/
def Site.sourceCheck (s : Site) (P : List (Decl .impure)) (reads : List Name)
    (params : List (Param .impure)) (member : Decl .impure) (m : Code .impure) : Bool :=
  decide (member.name ∉ Source.primNames) && decide (member.name ∉ reads) &&
  check P reads s.fields.length [] m &&
  (countedDecIds m ++ countedCallIds P m).isEmpty &&
  (s.temp.toList ++ s.drops P).all (fun z => decide (z.name ≠ s.call.fvarId.name)) &&
  decide (1 + (s.fields.length + s.fields.length + s.temp.toList.length) < 2 ^ 31) &&
  params.all (fun a => (s.drops P).all fun z => decide (z.name ≠ a.fvarId.name)) &&
  prefixCheck P reads (s.drops P) s.temp s.inputs &&
  Retaining.check s.call.fvarId 0 s.fields &&
  ContractLine.checkCountedWith true [] [] s.rest &&
  warmBigLets P reads (s.drops P) s.rest

/-- Return types checked on the caller stay valid after the straight-line
inputs, temporary release and all projection/increment pairs. -/
theorem Site.returns {s : Site} {ctx : Direct.Context} {ty : Expr}
    (parsed : Retaining.split? s.call.fvarId s.body = some (s.fields, s.rest))
    (ready : ReturnTypeReadiness.CodeReady ctx ty s.code) :
    ReturnTypeReadiness.CodeReady ctx ty s.rest := by
  have inputs : ∀ (ds : List (LetDecl .impure)) (next : Code .impure),
      ReturnTypeReadiness.CodeReady ctx ty (ds.foldr Code.let next) →
        ReturnTypeReadiness.CodeReady ctx ty next := by
    intro ds next
    induction ds with
    | nil => exact id
    | cons d ds ih => intro h; cases h; exact ih (by assumption)
  have tail := inputs s.inputs (.let s.call (continuation s.temp s.body)) ready
  cases tail with
  | letDecl tail =>
    have body : ReturnTypeReadiness.CodeReady ctx ty s.body := by
      cases eq : s.temp <;> rw [eq] at tail
      · exact tail
      · cases tail; assumption
    rw [Retaining.split_sound parsed] at body
    generalize s.fields = fs at body
    induction fs with
    | nil => cases body; assumption
    | cons pair fs ih =>
      cases pair
      cases body with | letDecl h => cases h; apply ih; assumption

end CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder

namespace CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.Simulation CertiLean.EmitC.RuntimeRefinement
open CertiLean.EndToEnd

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {module : BodyModule program functions}

/-- The usual body checker validates the continuation including its optional
release. A single witness covers all its fields and the numeric suffix. -/
def Site.witness (s : Site) (w : BodyWitness) :=
  match s.temp with
  | none => Retaining.witness w s.fields
  | some _ => BodyWitness.rc (Retaining.witness w s.fields)

/-- Validate the call against the helper table and all surrounding steps.
The outer caller itself need not belong to this table. -/
def Site.targetCheck (s : Site) (profile : BodyProfile program runtime projectionIds runtimeHeader base)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (callee : GeneratedCallee program runtime) (indices : Name → Nat) (index : Nat)
    (w : BodyWitness) : Bool :=
  module.checkBuilderInputs profile P callee indices
    (.let s.call (continuation s.temp s.body)) s.inputs &&
  module.checkPresentCallAt P callee.directContext callee.lowered.function index s.call
    (continuation s.temp s.body) &&
  (w.holes s.rest).isEmpty &&
  module.checkAtWith profile P callee true true (s.witness w) (continuation s.temp s.body) &&
  ((s.witness w).holes (continuation s.temp s.body)).isEmpty

/-- Extract the retention check and the optional release from one
continuation witness. No body fragment is taken as an unchecked hole. -/
theorem Site.continuationReady {s : Site} {w : BodyWitness}
    (checked : module.checkAtWith profile P callee true true (s.witness w)
      (continuation s.temp s.body) = true)
    (holes : ((s.witness w).holes (continuation s.temp s.body)).isEmpty = true) :
    module.checkAtWith profile P callee true true (Retaining.witness w s.fields) s.body = true ∧
    ∀ y, s.temp = some y →
      CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
        true module.statics module.cells false true (.dec y 1 true false none s.body) := by
  have ready := BodyModule.checkAtWith_sound (certified := certified) (tails := false)
    _ _ (fun hole mem => False.elim (by simp [List.isEmpty_iff.mp holes] at mem)) checked
  constructor
  · unfold Site.witness at checked
    cases eq : s.temp <;> rw [eq] at checked
    · exact checked
    · simp only [continuation, BodyModule.checkAtWith, BodyModule.checkBody, Bool.and_eq_true] at checked
      exact checked.2
  · intro y eq
    rw [eq] at ready
    exact ready

end CertiLean.CompCert.V318.Concrete.Runtime.IntBuilder
