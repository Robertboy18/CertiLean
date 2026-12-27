/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Counted.ReadRun

/-! # Module refinement for read-only calls that consume owned arguments -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime
open Lean Lean.Compiler.LCNF CertiLean CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open Source.Model

/-- The counted body check visits the continuation of each instruction
and every branch. Thus its restrictions on callees apply at every site. -/
theorem CountedSuffix.checked {code site : Code .impure} {P : List (Decl .impure)}
    {drops : Bool} {excluded : List Name} (suffix : CountedSuffix code site)
    (line : ContractLine.checkCountedWith drops excluded P code = true) :
    ContractLine.checkCountedWith drops excluded P site = true := by
  induction suffix with
  | refl => exact line
  | letNext _ ih | decNext _ ih =>
    simp only [ContractLine.checkCountedWith, Bool.and_eq_true] at line
    exact ih line.2
  | incNext _ ih | ssetNext _ ih | usetNext _ ih =>
    simp only [ContractLine.checkCountedWith] at line
    exact ih line
  | arm member _ ih =>
    simp only [ContractLine.checkCountedWith] at line
    exact ih (ContractLine.checkCountedWith_of_alternativeList line _ member)

/-- The caller supplies the roots of the selected declaration, with
multiplicity. A primitive outside the module has no entry obligation. -/
def readDropPreWith (funded : Bool) (P : List (Decl .impure)) (name : Name)
    (args : List CertiLean.Runtime.Value) (s : CertiLean.Runtime.State) : Prop :=
  ∀ d ∈ P, d.name = name → ∀ code, d.value = .code code →
    let roots := CertiLean.Runtime.ArgumentsReady (keptArguments (readDropParam code) d.params.toList args)
      s false false true
    if funded then roots ∧ readRoomAt true code s else roots

/-- Existing callers only supply the release budget. -/
abbrev readDropPre := readDropPreWith false

/-- When the counted check excludes module calls, its sites satisfy the
module precondition without claiming ownership of any borrowed argument. -/
theorem CountedSites.readDropPreWith {funded shared : Bool} {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {p : CertiLean.Runtime.Primitives} {code : Code .impure} {P : List (Decl .impure)}
    (sites : CountedSites ids good p (fun _ _ _ => True) true false (readDropFactWith funded shared) code false true)
    (line : ContractLine.checkCountedWith true [] P code = true) :
    CountedSites ids good p (readDropPreWith funded P) true false (readDropFactWith funded shared) code false true := by
  refine ⟨?_, sites.incs, sites.persistentIncs, sites.arms, sites.decs⟩
  intro d next suffix
  have held := sites.lets suffix
  have atLet := suffix.checked line
  unfold CountedLetSite at held ⊢
  cases h : d.value <;> rw [h] at held <;> first | exact held | skip
  all_goals refine ⟨held.1, ?_⟩
  all_goals intro name arguments eq _ _ _ _ decl member named
  all_goals simp [ContractLine.checkCountedWith, eq, ContractLine.checkValue] at atLet
  all_goals exact (atLet.1 decl member named).elim

/-- Lift the conservative sites to the original module precondition. -/
theorem CountedSites.readDropPreAt {shared : Bool} {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {p : CertiLean.Runtime.Primitives} {code : Code .impure} {P : List (Decl .impure)}
    (sites : CountedSites ids good p (fun _ _ _ => True) true false (readDropFactAt shared) code false true)
    (line : ContractLine.checkCountedWith true [] P code = true) :
    CountedSites ids good p (readDropPre P) true false (readDropFactAt shared) code false true :=
  CountedSites.readDropPreWith (funded := false) sites line

/-- Specialize the call precondition to one root per occurrence. -/
theorem CountedSites.readDropPre {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {p : CertiLean.Runtime.Primitives} {code : Code .impure} {P : List (Decl .impure)}
    (sites : CountedSites ids good p (fun _ _ _ => True) true false readDropFact code false true)
    (line : ContractLine.checkCountedWith true [] P code = true) :
    CountedSites ids good p (readDropPre P) true false readDropFact code false true :=
  CountedSites.readDropPreAt (shared := false) sites line

/-- Changing primitives does not affect binding. The state model
implements the same local write for every choice of primitives. -/
private theorem bindPrimitives {p q : CertiLean.Runtime.Primitives}
    (params : List (Param .impure)) (args : List CertiLean.Runtime.Value) (s : CertiLean.Runtime.State) :
    bindParams (CertiLean.Runtime.model p) params args s =
      bindParams (CertiLean.Runtime.model q) params args s := by
  induction params generalizing args s with
  | nil => cases args <;> rfl
  | cons param params ih =>
    cases args with
    | nil => rfl
    | cons v vs => exact ih vs (s.write param.fvarId v)

section

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (headers : ∀ {allocation source memory}, good allocation source memory →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (modelCall : primitives.call = prims.call)
    (literals : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true [] [] false true callee.code)

include keeps headers modelCall literals checkedProgramInput callees

/-- The ownership proof at each instruction lifts to the module's
body-refinement obligation. Internal calls would require transferring
ownership between frames and are excluded by the read check. -/
theorem DropsKeeps.readDropBodiesWith (funded shared : Bool)
    (checks : ∀ d ∈ P, ∀ code, d.value = .code code →
      ∃ fuel, readDropBodyCheckWith funded shared P fuel d.params.toList code = true)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P primitives directContext caller R) :
    BodiesRefineOnEntries (readDropPreWith funded P) (WithCounts 0 good) program runtime
      projectionIds P primitives.withArrayCalls functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withArrayCalls.call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed held bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call
          Source.Model.enter Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  obtain ⟨fuel, checked⟩ := checks _ member _ callee.value
  have boundAt := (bindParams_eq _ _ _).symm.trans bound
  -- Binding changes locals only. Transfer headroom through the same heap
  -- equality used by the ordinary argument ownership proof.
  have boundPrims := (bindPrimitives (p := prims) (q := primitives) _ _ _).trans boundAt
  have unique := distinct _ member
  have budget := held _ member rfl _ callee.value
  have roots : CertiLean.Runtime.ArgumentsReady
      (keptArguments (readDropParam callee.code) callee.declaration.params.toList arguments) state false false true := by
    cases funded
    · exact budget
    · exact budget.1
  have entered := readDropBodyCheckWith.entry checked unique boundPrims roots
  have entryRoom : readRoomAt funded callee.code boundState := by
    intro on pos
    subst funded
    obtain ⟨_, heap, _⟩ := keptArguments_of_bindParams (readDropParam callee.code) unique boundPrims
    exact (budget.2 rfl pos).of_heap_eq heap
  simp only [readDropBodyCheckWith, Bool.and_eq_true] at checked
  obtain ⟨⟨line, readCheck⟩, _⟩ := checked
  have sound : ∀ name, readDropExternal P name = true →
      ∀ args s t v, R name args s t v → t = s := by
    intro name ok args s t v called
    unfold readDropExternal at ok
    rw [CertiLean.EmitC.Utf8.Name.bytesBEq_eq] at ok
    simp at ok
    have base := Source.prim_of_closedCall_outside ok.2 (closedAt _ _ _ _ _ called)
    exact readDropName_sound name ok.1 args s t v
      (base.imp_left fun step => by rw [← modelCall]; exact step)
  have sites := CountedSites.of_readDropCheckWith funded shared (ids := projectionIds)
    (primitives := { primitives with call := R }) keeps.decrement keeps.release
    (fun _ _ _ _ h => literals _ _ _ _ h) sound readCheck
  exact keeps.callRunOfSites checkedProgramInput baseContext_eq bodyReady line
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ prim => Or.inl prim) (closedAt _ _ _ _ _ called))
    (arrays R closedAt _ _)
    (TableCallsRefineAt.of_closedCall (T := NatCallOp.table)
      NatCallOp.call_of_withArrayCalls closedAt)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ called))
    (sites.readDropPreWith line) (fun _ => headers) refined entries typed boundAt
    (fun _ => readDropFactWith.of_ready entered entryRoom) execution

/-- Specialize the body simulation to modules needing no increment headroom. -/
theorem DropsKeeps.readDropBodiesAt (shared : Bool)
    (checks : ∀ d ∈ P, ∀ code, d.value = .code code →
      ∃ fuel, readDropBodyCheckAt shared P fuel d.params.toList code = true)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P primitives directContext caller R) :
    BodiesRefineOnEntries (readDropPre P) (WithCounts 0 good) program runtime
      projectionIds P primitives.withArrayCalls functions :=
  keeps.readDropBodiesWith headers modelCall literals checkedProgramInput callees false shared
    checks distinct arrays

/-- Existing occurrence checks remain sufficient for the same module claim. -/
theorem DropsKeeps.readDropBodies
    (checks : ∀ d ∈ P, ∀ code, d.value = .code code →
      ∃ fuel, readDropBodyCheck P fuel d.params.toList code = true)
    (distinct : ∀ d ∈ P, (d.params.toList.map (·.fvarId.name)).Nodup)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P primitives directContext caller R) :
    BodiesRefineOnEntries (readDropPre P) (WithCounts 0 good) program runtime
      projectionIds P primitives.withArrayCalls functions :=
  keeps.readDropBodiesAt headers modelCall literals checkedProgramInput callees false
    checks distinct arrays

end

end CertiLean.CompCert.V318.Concrete.Runtime
