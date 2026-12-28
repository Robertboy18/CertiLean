/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.TableWitness

/-!
# Supplementing one operation of an existing table

The proof can use disjoint dispatch internally when an added operation
covers every old step at that name. The original name and every original
call remain available in the public semantics.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

namespace CheckedTable

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified : Program.Certificate moduleName declarationNames output resolved runtimeBoundary
    LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : JoinedCallee program runtime} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
  {tails joins drops tags scalars closures : Bool} {excluded : List Name}
  {checked : List (Decl .impure)} {gives : Source.Model.ForeignAnswers}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {fieldReads : Bool} {ambient : JoinEnv}
  {Op : Type} {T : Source.Model.CallTable Op} {op : Op}
  {definitions : List (Clight.Ident × Clight.GlobDef)}

/-- At an overlapping symbol every old call must already be one of the
supplementary steps. In particular an ordinary scheduler is never removed. -/
def Covers (T : Source.Model.CallTable Op) (p : CertiLean.Runtime.Primitives) : Prop :=
  ∀ op args s t v, p.call (T.name op) args s t v → T.Step op args s t v

/-- Factor the union into disjoint parts for the external-call proof.
The source semantics retain the original union. -/
def remainder (T : Source.Model.CallTable Op) (p : CertiLean.Runtime.Primitives) :
    CertiLean.Runtime.Primitives :=
  { p with call := fun name args s t v =>
      (∀ op, T.name op ≠ name) ∧ p.call name args s t v }

/-- Reordering the calls and factoring the union loses no executions. -/
theorem Covers.insert (covers : Covers T (primitives.withTables gives)) {f args s t v}
    (called : ((primitives.withTable T).withTables gives).call f args s t v) :
    ((remainder T (primitives.withTables gives)).withTable T).call f args s t v := by
  rcases CheckedTable.insert called with old | extra
  · by_cases existsOp : ∃ op, T.name op = f
    · obtain ⟨op, rfl⟩ := existsOp
      exact .inr ⟨op, rfl, covers op _ _ _ _ old⟩
    · exact .inl ⟨fun op same => existsOp ⟨op, same⟩, old⟩
  · exact .inr extra

/-- Use a proof of the covering operation at every occurrence, including
old calls with the same symbol, in every compatible caller frame. -/
theorem Covers.provides {bindings : Bindings Op}
    {frame : BodyFrame certified program runtime ids P (primitives.withTable T) functions callee
      pointers cells tails joins drops tags scalars closures excluded checked gives codes good}
    (covers : Covers T (primitives.withTables gives))
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier (T.symbol op), .function fn) ∈ program.input.definitions)
    (listed : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier (T.symbol op), .function fn) ∈ definitions)
    (typed : ∀ {op type}, ExternResultType (bindings.resultScalar op) type →
      ∀ args s t v, T.Step op args s t v → GeneratedValueType v type)
    (calls : let p := remainder T (primitives.withTables gives)
      (∀ f args s t v, frame.R f args s t v →
        Source.closedCall (rt := CertiLean.Runtime.model p) P (p.withTable T).call
          Source.Model.enter Source.Model.leave f args s t v) →
      TableCallsRefineAt T (WithCounts 0 good) program runtime ids P p
        callee.directContext callee.lowered.function frame.R (definitions := definitions)) :
    Witness.CallsIn bindings T frame fieldReads := by
  intro op d next ambient accepted rest
  unfold Bindings.check at accepted
  split at accepted
  · rename_i fn found
    let p := remainder T (primitives.withTables gives)
    have closed : ∀ f args s t v, frame.R f args s t v →
        Source.closedCall (rt := CertiLean.Runtime.model p) P (p.withTable T).call
          Source.Model.enter Source.Model.leave f args s t v :=
      fun _ _ _ _ _ called =>
        Source.closedCall_mono (rt := CertiLean.Runtime.model (primitives.withTable T))
          (wider := (p.withTable T).call) p.call
          (fun _ _ _ _ _ => covers.insert) (frame.run.closed _ _ _ _ _ called)
    intro _ _ ready _ _ same _
    exact CheckedTable.step (primitives := p) (frame.run.keeps.withCounts 0) frame.safe
      (fun _ _ _ _ old => old.1 op rfl) closed (calls closed) typed nodup
      (member found) (listed found) accepted (rest ready.letDecl_next same)
  · cases accepted

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
