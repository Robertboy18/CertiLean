/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Counted.BodyFrame
public import CertiLean.Contract.Counted.Import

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
  {fieldReads : CertiLean.Runtime.DeleteReads} {ambient : JoinEnv}
  {Op : Type} {T : Source.Model.CallTable Op} {op : Op}
  {definitions : List (Clight.Ident × Clight.GlobDef)}

/-- The operations supplied in a given file. A caller need only link the
operations that its witnesses actually use. -/
structure Bindings (Op : Type) where
  fundef : Op → Option Clight.Fundef
  resultScalar : Op → Option Name
  /-- Permit ordinary imports only with a proof for their distinct calling convention. -/
  ordinary : Bool := false

/-- An imported declaration can be called at the precise type in the
emitted prototype, with the caller's local variables unchanged. -/
def ImportRuns (bindings : Bindings Op) (T : Source.Model.CallTable Op)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ op fn, bindings.fundef op = some fn →
    ∀ params ret cc, ClightSemantics.fundefType fn = .function params ret cc →
    ∀ {resultTyped : CertiLean.Runtime.Value → Prop} {values state finalState result},
      T.Step op values state finalState result → resultTyped result →
      (∀ x, finalState.read x = state.read x) ∧
        FundefCallRunAt good program runtime ids fn params resultTyped
          (presentBy (T.dropped op) values) state finalState result

/-- For tables used only at standard externs, the proof obligation is
definitionally the existing extern call rule. -/
def CallRules (ordinary : Bool) (standard imported : Prop) : Prop :=
  if ordinary then standard ∧ imported else standard

/-- The extern call rule remains available independently of the import flag. -/
theorem CallRules.standard {ordinary : Bool} {s i : Prop} (h : CallRules ordinary s i) : s := by
  cases ordinary
  · exact h
  · exact h.1

/-- An import-enabled table provides the additional typed function call. -/
theorem CallRules.imported {ordinary : Bool} {s i : Prop} (h : CallRules ordinary s i)
    (enabled : ordinary = true) : i := by
  subst ordinary
  exact h.2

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
    CallRules bindings.ordinary
      (TableCallsRefineAt T (WithCounts 0 good) program runtime ids P (primitives.withTables gives)
        callee.directContext callee.lowered.function R (definitions := definitions))
      (ImportRuns bindings T program runtime ids (WithCounts 0 good))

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
    (d : LetDecl .impure) (next : Code .impure) (box : Bool := false) : Bool :=
  match bindings.fundef op with
  | some fn =>
    let standard := CheckedTable.check T op fn (bindings.resultScalar op) callee P d next
    if bindings.ordinary then standard ||
      importCheck T op fn (bindings.resultScalar op) callee P d next box
    else standard
  | none => false

/-- Transfer a checked table call using the primitives that describe
its disjoint part. The source relation can include earlier routes to
the same operations, provided that every such step is covered. For an
imported call, a retained erased argument uses the checked box header. -/
theorem Bindings.stepOf {p : CertiLean.Runtime.Primitives}
    {frame : BodyFrame certified program runtime ids P (primitives.withTable T) functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good}
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (member : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier (T.symbol op), .function fn) ∈ program.input.definitions)
    (listed : ∀ {op fn}, bindings.fundef op = some fn →
      (LP64ClightContext.sourceIdentifier (T.symbol op), .function fn) ∈ definitions)
    (typed : ∀ {op type}, ExternResultType (bindings.resultScalar op) type →
      ∀ args s t v, T.Step op args s t v → GeneratedValueType v type)
    (disjoint : ∀ op args s t v, ¬ p.call (T.name op) args s t v)
    (closed : ∀ f args s t v, frame.R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model { primitives with call := p.call }) P
        ({ primitives with call := p.call }.withTable T).call
        Source.Model.enter Source.Model.leave f args s t v)
    (runs : CallRules bindings.ordinary
      (TableCallsRefineAt T (WithCounts 0 good) program runtime ids P
        { primitives with call := p.call } callee.directContext callee.lowered.function frame.R (definitions := definitions))
      (ImportRuns bindings T program runtime ids (WithCounts 0 good)))
    {box : Bool}
    (header : box = true → Nonempty
      (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (accepted : bindings.check T op callee P d next box = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  unfold Bindings.check at accepted
  split at accepted
  · rename_i fn found
    have choice : CheckedTable.check T op fn (bindings.resultScalar op) callee P d next = true ∨
        (bindings.ordinary = true ∧
         importCheck T op fn (bindings.resultScalar op) callee P d next box = true) := by
      cases enabled : bindings.ordinary <;> simpa [enabled] using accepted
    intro _ _ ready _ _ same _
    rcases choice with standard | ⟨enabled, imported⟩
    · exact CheckedTable.step (primitives := { primitives with call := p.call })
        (frame.run.keeps.withCounts 0) frame.safe (disjoint op) closed
        runs.standard typed nodup (member found)
        (listed found) standard (rest ready.letDecl_next same)
    obtain ⟨call, named, sameFn, _, _, notTail, outside, dropped, needBox, resultType⟩ :=
      importCheck_sound nodup (member found) imported
    have absent := disjoint op
    rw [← named] at absent
    have keeps := frame.run.keeps.withCounts 0
    intro valid avoids below unreserved _ _ _ _ _ located
    refine LocatedRecursiveWith.presentCallLetStep_of_lowering
      (invariant := some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads ambient state (.let d next))
      (nextInvariant := some fun state => CertiLean.Runtime.InPlaceAtWith fieldReads ambient state next)
      (pre := WithCounts 0 good) (post := WithCounts 0 good) (afterStore := WithCounts 0 good) (P := P)
      (fun _ _ _ _ _ relation _ _ extension _ existing tied =>
        keeps.preserve tied relation.runtime extension existing)
      call.toPresentLetTarget ?_ notTail (fun d mem eq => absurd eq (outside d mem))
      (callee.argumentsSetups frame.run.programInput frame.run.compatibility
        located.entry.invariant.localEntry.functionAllocation call.argumentTypes
        (fun erased => header (needBox erased)))
      (fun destination _ _ _ emission _ lowering fresh =>
        ⟨_, _, call.lowering_setup destination emission lowering fresh⟩)
      (fun _ _ _ _ called _ => typed resultType _ _ _ _
        (Source.Model.CallTable.step_of_closedCall named outside absent (closed _ _ _ _ _ called)))
      (fun _ _ _ _ _ _ _ outcome _ _ _ tied =>
        keeps.write tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
      (fun _ _ _ guarded evaluation =>
        CertiLean.Runtime.InPlaceAtWith.letStep guarded frame.safe evaluation)
      (rest ready.letDecl_next same) valid avoids below unreserved located
    intro values state finalState result _ called
    have step := Source.Model.CallTable.step_of_closedCall named outside absent
      (closed _ _ _ _ _ called.2)
    erw [presentEntries_eq_presentBy, dropped]
    exact runs.imported enabled op call.fundef (sameFn.symm ▸ found)
      _ _ _ call.fundefTyped (resultTyped := ModuleResultTyped P call.name) step
      (fun ⟨d, member, eq⟩ => absurd eq (outside d member))
  · cases accepted

/-- The extra call in the counted body uses the same setup, store and
continuation as a directly checked table call. -/
theorem Refines.step
    {frame : BodyFrame certified program runtime ids P (primitives.withTable T) functions callee
    pointers cells tails joins drops tags scalars closures excluded checked gives codes good}
    (rules : Refines bindings T program runtime ids P primitives gives callee good definitions)
    {box : Bool}
    (header : box = true → Nonempty
      (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (accepted : bindings.check T op callee P d next box = true)
    (rest : frame.Runs fieldReads next ambient) :
    frame.Runs fieldReads (.let d next) ambient := by
  have closed : ∀ f args s t v, frame.R f args s t v →
      Source.closedCall (rt := CertiLean.Runtime.model (primitives.withTables gives)) P
        ((primitives.withTables gives).withTable T).call Source.Model.enter Source.Model.leave
        f args s t v :=
    fun _ _ _ _ _ called =>
      Source.closedCall_mono (rt := CertiLean.Runtime.model (primitives.withTable T))
        (wider := ((primitives.withTables gives).withTable T).call) (primitives.withTables gives).call
        (fun _ _ _ _ _ => insert) (frame.run.closed _ _ _ _ _ called)
  intro result bodyState
  exact bindings.stepOf (p := primitives.withTables gives) (frame := frame) rules.nodup rules.member rules.listed rules.typed
    rules.absent closed (rules.calls frame.R closed) header accepted rest (result := result) (bodyState := bodyState)

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime
