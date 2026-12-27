/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Numbers.WordStep

/-! # Nullary functions returning a natural literal through the allocating helper -/

@[expose] public section

namespace CertiLean.EndToEnd.NumberInit.Literal

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Tactic.Header.Inline CertiLean.Tactic.Header.Inline.ToNat
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge CertiLean.EmitC.RuntimeRefinement
open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header

open CertiLean.CompCert.V318.Concrete.Laws
local notation "ctx" => LP64ClightContext.context
local notation "obj" => RuntimeHeaderClight.objectPointerType ctx
local notation "wordName" => LP64ClightContext.sourceIdentifier "lean_uint64_to_nat"

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {ghost : MpzGhost} {entry world : BlockAllocation}
  {need : RouteConfig} {codes : Name → Value} {strings : Prop}
  {s : CertiLean.Runtime.State} {memory : Memory.State}
  {locals : ClightSemantics.LocalEnvironment (clightModel program runtime)}

/-- Recognize the full, unsigned 64-bit interval above the tagged range.
The result must be the very local assigned by the literal. -/
def accepts : Lean.Compiler.LCNF.Code .impure → Bool
  | .let d (.return x) => match d.value with
    | .lit (.nat n) => x == d.fvarId && decide (2 ^ 63 ≤ n ∧ n < UInt64.size) &&
      Direct.isObjectType d.type
    | _ => false
  | _ => false

/-- A successful check fixes the shape and both numeric bounds of the body. -/
theorem shape {code : Lean.Compiler.LCNF.Code .impure} (h : accepts code = true) :
    ∃ (d : LetDecl .impure) (n : Nat), code = .let d (.return d.fvarId) ∧
      d.value = .lit (.nat n) ∧ 2 ^ 63 ≤ n ∧ n < UInt64.size ∧
      Direct.isObjectType d.type = true := by
  unfold accepts at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, large, fits⟩, object⟩ := h
  exact ⟨_, _, rfl, by assumption, large, fits, object⟩

/-- Invoke the checked generated function and return its freshly
allocated object and count to its caller. No initialized-global premise
is needed for a literal whose value fits in one immediate C argument. -/
theorem call {input : Closing.Input} (ready : input.LineCalleeReady)
    (words : input.DefinesWords) (framed : ghost.Framed) [ghost.headed.Route entry]
    (data : DataRuntimeIncludes runtime input.program ids)
    (big : ContractLayer.IncludesOf Contract.BigWord.bigUInt64.entries runtime ghost.headed)
    {primitives : CertiLean.Runtime.Primitives}
    (refines : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (parameters : input.declaration.params.toList = [])
    (check : accepts input.code = true) {last : CertiLean.Runtime.State} {v : SourceValue}
    (execution : Exec (CertiLean.Runtime.model primitives) .empty (Source.Model.enter s)
      input.code (.returned v last)) :
    ClightCallRunAtWarm (WithCounts 0 (RouteTie need codes strings ghost.headed entry))
      (fun _ _ _ => True) input.program runtime ids input.function
      (GeneratedValueType · input.declaration.type) [] s (Source.Model.leave s last) v := by
  let callee := ready.callee input.program runtime
  have params : callee.declaration.params.toList = [] := parameters
  have environment : ErasedLetProgramEnvironment input.programCertificate input.program runtime
      callee.declaration callee.directContext callee.lowered.function := ⟨rfl, rfl, callee.functionNames⟩
  let tie := RouteTie need codes strings ghost.headed entry
  have keeps : KeepsRouteStep need.scalars ids codes tie := RouteTie.step framed.headed
  have bound : bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList []
      (Source.Model.enter s) = some (Source.Model.enter s) := by
    rw [params]
    rfl
  obtain ⟨d, n, body, literal, large, fits, object⟩ := shape check
  have eq : callee.code = .let d (.return d.fvarId) := body
  intro reserved w m args caller ls ts k tmp relation good valid _ related casted
  exact ClightCallRunAt.of_locatedRecursiveOn_warm callee (invariant := none)
    (primitives := primitives) (good := WithCounts 0 tie) (pre := WithCounts 0 tie)
    (premise := WithCounts 0 tie) (projectionIds := ids)
    (warm := fun _ _ _ => True)
    (by
      intro r a mem _ _ l _ root ext
      have returns := callee.returnTypesReady
      rw [eq] at returns ⊢
      refine step words.boundary framed data big refines rfl literal large fits object
        (fun located => environment.wordIdentifierAbsent located) ?_
      exact LocatedRecursiveWith.returnLocal_at (fvarId := d.fvarId)
        (fun _ _ _ _ rel freed count => keeps.tieSteps.freeListCounts count rel
          (fun _ inside => localBlock_of_mem_blocksOfLocals inside) freed)
        returns.letDecl_next.returned)
    bound (SourceStateTyped.enter _ s) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ rel counts grow preserved =>
      let c := keeps.tieSteps.preserveCounts counts rel grow preserved
      ⟨c.1, keeps.heap c.2 rfl⟩)
    execution (fun _ _ both => ⟨both.1, keeps.heap both.2 rfl⟩)
    reserved w m args caller ls ts k tmp relation good valid trivial
    (by rw [params]; exact related) casted

end CertiLean.EndToEnd.NumberInit.Literal
