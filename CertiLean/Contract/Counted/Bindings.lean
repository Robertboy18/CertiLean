/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.BodyFrame
public import CertiLean.Contract.Counted.CheckedTable

/-!
# Connecting an extra table to a counted frame

A binding selects the C function and result type for an operation. An absent
binding rejects the call. The proof of the bindings is uniform in the
recursive call relation. A module may use any of the ordinary counted
tables as well, with the same foreign answers as before.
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

/-- The operations supplied in a given file. A caller need only link the
operations that its witnesses actually use. -/
structure Bindings (Op : Type) where
  fundef : Op → Option Clight.Fundef
  resultScalar : Op → Option Name

/-- Evidence connecting the selected declarations to the generated program,
the source and the counted simulation of the additional table. -/
structure Refines (bindings : Bindings Op) (T : Source.Model.CallTable Op)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (gives : Source.Model.ForeignAnswers)
    (callee : JoinedCallee program runtime)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (definitions : List (Clight.Ident × Clight.GlobDef)) : Prop where
  nodup : (program.input.definitions.map Prod.fst).Nodup
  member : ∀ {op fn}, bindings.fundef op = some fn →
    (LP64ClightContext.sourceIdentifier (T.symbol op), .function fn) ∈ program.input.definitions
  listed : ∀ {op fn}, bindings.fundef op = some fn →
    (LP64ClightContext.sourceIdentifier (T.symbol op), .function fn) ∈ definitions
  typed : ∀ {op type}, ExternResultType (bindings.resultScalar op) type →
    ∀ args state later result, T.Step op args state later result → GeneratedValueType result type
  absent : ∀ op args state later result,
    ¬ (primitives.withTables gives).call (T.name op) args state later result
  calls : ∀ R : Source.CallRel (CertiLean.Runtime.model (primitives.withTables gives)),
    (∀ f args s t v, R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model (primitives.withTables gives)) P
        ((primitives.withTables gives).withTable T).call Source.Model.enter Source.Model.leave
        f args s t v) →
    TableCallsRefineAt T (WithCounts 0 good) program runtime ids P (primitives.withTables gives)
      callee.directContext callee.lowered.function R (definitions := definitions)

/-- Adding the ordinary tables before the extra table covers every call
available in the opposite order, without restricting any schedule. -/
theorem insert {f args s t v}
    (called : ((primitives.withTable T).withTables gives).call f args s t v) :
    ((primitives.withTables gives).withTable T).call f args s t v := by
  rcases called with ((((base | extra) | array) | nat) | exacts) | other
  · exact .inl (.inl (.inl (.inl (.inl base))))
  · exact .inr extra
  · exact .inl (.inl (.inl (.inl (.inr array))))
  · exact .inl (.inl (.inl (.inr nat)))
  · exact .inl (.inl (.inr exacts))
  · exact .inl (.inr other)

variable {bindings : Bindings Op} {d : LetDecl .impure} {next : Code .impure}

/-- Look up the C declaration of a checked call. -/
def Bindings.check (bindings : Bindings Op) (T : Source.Model.CallTable Op)
    (op : Op) (callee : JoinedCallee program runtime) (P : List (Decl .impure))
    (d : LetDecl .impure) (next : Code .impure) : Bool :=
  match bindings.fundef op with
  | some fn => CheckedTable.check T op fn (bindings.resultScalar op) callee P d next
  | none => false

/-- The extra call in the counted body uses the same setup, store and
continuation as a directly checked table call. -/
theorem Refines.step
    {frame : BodyFrame certified program runtime ids P (primitives.withTable T) functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good}
    (rules : Refines bindings T program runtime ids P primitives gives callee good definitions)
    (accepted : bindings.check T op callee P d next = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  unfold Bindings.check at accepted
  split at accepted
  · rename_i fn found
    have closed : ∀ f args s t v, frame.R f args s t v →
        Source.closedCall (rt := CertiLean.Runtime.model (primitives.withTables gives)) P
          ((primitives.withTables gives).withTable T).call Source.Model.enter Source.Model.leave
          f args s t v :=
      fun _ _ _ _ _ called =>
        Source.closedCall_mono (rt := CertiLean.Runtime.model (primitives.withTable T))
          (wider := ((primitives.withTables gives).withTable T).call) (primitives.withTables gives).call
          (fun _ _ _ _ _ => insert) (frame.run.closed _ _ _ _ _ called)
    intro _ _ ready _ _ same _
    exact CheckedTable.step (primitives := primitives.withTables gives)
      (frame.run.keeps.withCounts 0) frame.safe (rules.absent op) closed
      (rules.calls frame.R closed) rules.typed rules.nodup (rules.member found)
      (rules.listed found) accepted (rest ready.letDecl_next same)
  · cases accepted

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
