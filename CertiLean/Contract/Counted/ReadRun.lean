/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Counted.OwnedRun
public import CertiLean.Contract.Counted.ReadDrops
public import CertiLean.Simulation.Concrete.Closure.OwnedBody

/-! # Clight calls of checked read-only bodies with owned arguments -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

open Source.Model

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- A member of the compiled module may shadow a primitive. Only external
calls can use the state preservation proof from the model's read table. -/
def readDropExternal (P : List (Decl .impure)) (name : Name) : Bool :=
  readDropName name && !(P.any fun d => d.name == name)

/-- A closed call accepted as an external read preserves the source state.
No assumption about the behavior of other module members is needed. -/
theorem readDropExternal_sound {P : List (Decl .impure)} (name : Name)
    (ok : readDropExternal P name = true) {args s t v}
    (call : Source.closedCall (rt := CertiLean.Runtime.model prims) P
      prims.withArrayCalls.call enter leave name args s t v) : t = s := by
  unfold readDropExternal at ok
  rw [CertiLean.EmitC.Utf8.Name.bytesBEq_eq] at ok
  simp at ok
  exact readDropName_sound name ok.1 args s t v (Source.prim_of_closedCall_outside ok.2 call)

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq in
/-- Only owned parameters that actually appear in a drop need a root.
Borrowed parameters cannot supply a reference to consume. -/
def readDropParam (code : Code .impure) (param : Param .impure) : Bool :=
  !param.borrow && (countedDecIds code).elem param.fvarId

/-- Validate the body and match every drop to a distinct owned parameter.
Checking a permutation permits any release order. A duplicate drop cannot
be justified by testing membership of each local independently. -/
def readDropBodyCheckWith (funded shared : Bool) (P : List (Decl .impure)) (fuel : Nat)
    (params : List (Param .impure)) (code : Code .impure) : Bool :=
  ContractLine.checkCountedWith true [] P code &&
  readDropCheckWith funded (readDropExternal P) fuel code &&
  (CertiLean.Runtime.consumeOwned (readDropRoots shared code)
    ((params.filter (readDropParam code)).map Param.fvarId)).isSome

/-- Parameter binding writes the supplied arguments into distinct locals.
The checked consumption order therefore transports the caller's reference
budget to the pending drops in the callee. -/
theorem readDropBodyCheckWith.entry {funded shared : Bool} {P : List (Decl .impure)} {fuel : Nat}
    {params : List (Param .impure)} {code : Code .impure}
    {arguments : List CertiLean.Runtime.Value} {state entry : CertiLean.Runtime.State}
    (checked : readDropBodyCheckWith funded shared P fuel params code = true)
    (distinct : (params.map fun p => p.fvarId.name).Nodup)
    (bound : bindParams (CertiLean.Runtime.model prims) params arguments (enter state) = some entry)
    (ready : CertiLean.Runtime.ArgumentsReady
      (keptArguments (readDropParam code) params arguments) state false false true) :
    CertiLean.Runtime.OwnedLocalsReady (readDropRoots shared code) [] entry false false true := by
  simp only [readDropBodyCheckWith, Bool.and_eq_true, Option.isSome_iff_exists] at checked
  obtain ⟨rest, consumed⟩ := checked.2
  obtain ⟨read, heap, next, _⟩ := keptArguments_of_bindParams (readDropParam code) distinct bound
  have all : CertiLean.Runtime.OwnedLocalsReady
      ((params.filter (readDropParam code)).map Param.fvarId) [] entry false false true := by
    apply CertiLean.Runtime.OwnedLocalsReady.of_arguments
    rw [read]
    exact ready.of_heap_eq heap next
  have ordered := all.perm (CertiLean.Runtime.consumeOwned_perm consumed)
  exact readySublist ordered (List.sublist_append_left _ _)

/-- The ordinary checker allows increments only after all releases. -/
abbrev readDropBodyCheckAt := readDropBodyCheckWith false

/-- Binding preserves the original release budget without any headroom premise. -/
theorem readDropBodyCheckAt.entry {shared : Bool} {P : List (Decl .impure)} {fuel : Nat}
    {params : List (Param .impure)} {code : Code .impure}
    {arguments : List CertiLean.Runtime.Value} {state entry : CertiLean.Runtime.State}
    (checked : readDropBodyCheckAt shared P fuel params code = true)
    (distinct : (params.map fun p => p.fvarId.name).Nodup)
    (bound : bindParams (CertiLean.Runtime.model prims) params arguments (enter state) = some entry)
    (ready : CertiLean.Runtime.ArgumentsReady
      (keptArguments (readDropParam code) params arguments) state false false true) :
    CertiLean.Runtime.OwnedLocalsReady (readDropRoots shared code) [] entry false false true :=
  readDropBodyCheckWith.entry (funded := false) checked distinct bound ready

/-- The conservative check charges all occurrences, including those in other arms. -/
def readDropBodyCheck := readDropBodyCheckAt false

/-- The conservative entry proof is the unshared instance. -/
theorem readDropBodyCheck.entry {P : List (Decl .impure)} {fuel : Nat}
    {params : List (Param .impure)} {code : Code .impure}
    {arguments : List CertiLean.Runtime.Value} {state entry : CertiLean.Runtime.State}
    (checked : readDropBodyCheck P fuel params code = true)
    (distinct : (params.map fun p => p.fvarId.name).Nodup)
    (bound : bindParams (CertiLean.Runtime.model prims) params arguments (enter state) = some entry)
    (ready : CertiLean.Runtime.ArgumentsReady
      (keptArguments (readDropParam code) params arguments) state false false true) :
    CertiLean.Runtime.OwnedLocalsReady (countedDecIds code) [] entry false false true :=
  readDropBodyCheckAt.entry (shared := false) checked distinct bound ready

/-- Full call simulation for a counted body passing the read and drop check.
The entry owns one root per pending decrement. The checker derives every
intermediate ownership fact, including changes of branch and final drops. -/
theorem DropsKeeps.readDropCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P prims functions callee
        true [] [] false true callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith true excluded checked callee.code = true)
    {R : Source.CallRel (CertiLean.Runtime.model prims)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model prims) P
          prims.withArrayCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P prims callee.directContext callee.lowered.function R)
    {fuel : Nat}
    (check : readDropCheck (readDropExternal P) fuel callee.code = true)
    (headers : ∀ {allocation source memory}, good allocation source memory →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (refined :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (parameters : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model prims) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entered : state.HeapBelowNext →
      CertiLean.Runtime.OwnedLocalsReady (countedDecIds callee.code) [] entryState false false true)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model prims) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  exact keeps.callRunOfSites checkedProgramInput baseContext_eq bodyReady line
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ prim => Or.inl prim) (closed _ _ _ _ _ called))
    arrays
    (TableCallsRefineAt.of_closedCall (T := NatCallOp.table)
      NatCallOp.call_of_withArrayCalls closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
    (CountedSites.of_readDropCheck keeps.decrement keeps.release (fun _ _ _ _ h => h)
      (fun name ok _ _ _ _ called => readDropExternal_sound name ok (closed _ _ _ _ _ called))
      check)
    (fun _ => headers) refined.on (entries.imp fun _ _ _ _ _ _ _ run _ => run) parameters bound
    (fun below => readDropFactAt.of_ready (shared := false) (code := callee.code) (entered below)) execution

/-- Discharge the body shape and entry obligations of `readDropCallRun`
with a single check on the compiler output. The caller supplies ownership
only for the arguments selected by the check. -/
theorem DropsKeeps.readDropCallRunOfCheck
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P prims functions callee
        true [] [] false true callee.code)
    {R : Source.CallRel (CertiLean.Runtime.model prims)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model prims) P
          prims.withArrayCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P prims callee.directContext callee.lowered.function R)
    {fuel : Nat}
    (check : readDropBodyCheck P fuel callee.declaration.params.toList callee.code = true)
    (distinct : (callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (headers : ∀ {allocation source memory}, good allocation source memory →
      PayloadHeaders CertiLean.Runtime.Payload.ScalarOf true allocation source memory)
    (refined :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
            EntriesRun (ClightCallRunAt (WithCounts 0 good) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (parameters : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model prims) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (ready : CertiLean.Runtime.ArgumentsReady
      (keptArguments (readDropParam callee.code) callee.declaration.params.toList arguments)
      state false false true)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model prims) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 good) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have entered := readDropBodyCheck.entry check distinct bound ready
  simp only [readDropBodyCheck, readDropBodyCheckAt, readDropBodyCheckWith, Bool.and_eq_true] at check
  obtain ⟨⟨line, checked⟩, _⟩ := check
  exact keeps.readDropCallRun checkedProgramInput baseContext_eq bodyReady line closed arrays
    checked headers refined entries parameters bound (fun _ => entered) execution

end CertiLean.CompCert.V318.Concrete.Runtime
