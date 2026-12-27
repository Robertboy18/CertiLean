/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Drops
public import CertiLean.Contract.Deep.Fields

/-!
# The calls and bodies with checked drops that project nested constructor objects

`MpzGhost.Framed.deepFieldsCallRun` is the call of a body with checked drops
(`MpzGhost.Framed.countedInvariantCallRun`) at the invariant
`State.HeapBelowNext ∧ State.DeepBig deep`, for a list `deep` of locals with a depth each: the
locals that the checked drops release are big numbers (depth `0`), and a projection of a local of
depth `depth + 1` has depth `depth` (`DeepFieldLet.of_objectProjection`), so a body may project a
field of a projected field and write the local of the inner object. The body has no `del` and no
`oset` (`DelFree`, `SetFree`), so its runs and the closed calls of its module keep the heap fields
(`Primitives.KeepsBigFields.closedCall`). `MpzGhost.Framed.deepSetsBodiesRefineOn` is the same for
the bodies of a module, at a list of locals and depths for each body, from the calls of
`deepSetsArguments`. It holds for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
**The call of a body with checked drops that projects nested constructor objects refines under the
counts and the tie.**

At the premises of `MpzGhost.Framed.countedInvariantCallRun` without the invariant, with
primitives that keep the big numbers and the heap fields (`primitivesKeep`, `fieldsKeep`), a
module whose bodies have no `del` and no `oset` (`free`), a list `deep` of locals and depths that
has the locals that the checked drops release at depth `0` (`decs`), `let`s that are
`DeepFieldLet` at `deep` (`deepLets`; `DeepFieldLet.of_objectProjection` for a projection of a
local one depth deeper), calls of `R` that refine from the calls of a precondition `pre`
(`refined`), also from the arguments that the C functions take (`entries`, `EntriesRun`), that the
invariant gives at the values of the arguments of each call of the body (`callsPre`), and arguments
of the depths of the parameters (`deepParams`, `State.DeepParams`) in the caller state: the call is
a `ClightCallRunAt` under `WithCounts 0 (MpzTied ghost.headed entry)` from the arguments of the
parameters that are not void (`nonvoidEntries`). It is `MpzGhost.Framed.countedInvariantCallRun`
at the invariant `State.HeapBelowNext ∧ State.DeepBig deep`, which `State.KeepsBigBelow.deepBig`
(increments, stores and checked drops) and `State.DeepBig.letPreserves` (the `let`s, over
`Primitives.KeepsBigFields.closedCall`) keep, and which holds at the entry by
`State.heap_next_of_bindParams` and `State.DeepBig.of_enter_bindParams`. It holds for every
program.
-/
theorem MpzGhost.Framed.deepFieldsCallRun
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    (primitivesKeep : primitives.KeepsBig) (fieldsKeep : primitives.KeepsBigFields)
    (free :
      ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body ∧ CertiLean.SetFree body)
    {deep : List (FVarId × Nat)}
    (decs : ∀ ⦃objectId : FVarId⦄, objectId ∈ countedDecIds callee.code → (objectId, 0) ∈ deep)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (deepLets :
      ∀ declaration ∈ ContractLine.countedLets callee.code,
        CertiLean.Runtime.DeepFieldLet { primitives with call := R } deep declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (refined :
      CallsRefineOn pre (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds
        P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAt (WithCounts 0 (MpzTied ghost.headed entry)) program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            source.HeapBelowNext ∧ source.DeepBig deep →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (deepParams : state.DeepParams deep callee.declaration.params.toList arguments)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have entryCall :=
    (Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans bound
  have entryHeap := CertiLean.Runtime.State.heap_next_of_bindParams bound
  obtain ⟨callsKeep, callsFields⟩ :=
    CertiLean.Runtime.Primitives.KeepsBigFields.closedCall primitivesKeep fieldsKeep
      (fun called => ⟨primitivesKeep.call called, fieldsKeep.call called⟩) free closed
  exact framed.countedInvariantCallRun checkedProgramInput baseContext_eq bodyReady line closed
    (invariant := fun source => source.HeapBelowNext ∧ source.DeepBig deep)
    (fun holds _ member => holds.2 (decs member))
    (fun holds step => step.keepsBigBelow.deepBig (fun _ => step.fieldsKeptBelow) holds)
    (fun holds set => set.keepsBigBelow.deepBig (fun _ => set.fieldsKeptBelow) holds)
    (fun holds set => set.keepsBigBelow.deepBig (fun _ => set.fieldsKeptBelow) holds)
    (fun holds decrement =>
      decrement.keepsBigBelow.deepBig (fun _ => decrement.fieldsKeptBelow) holds)
    (fun declaration member =>
      CertiLean.Runtime.State.DeepBig.letPreserves callsKeep callsFields
        (deepLets declaration member))
    refined entries callsPre typed bound
    (fun bounded =>
      ⟨fun address object lookup => by
          rw [entryHeap.1] at lookup
          rw [entryHeap.2]
          exact bounded address object lookup,
        CertiLean.Runtime.State.DeepBig.of_enter_bindParams
          (primitives := { primitives with call := R }) entryCall deepParams⟩)
    execution


/-- `deepSetsArguments P deep name values state`: for every declaration `d` of `P` named `name` with
a body `code`, the arguments `values` are `State.DeepParams (deep d code)` in `state`. -/
def deepSetsArguments (P : List (Decl .impure))
    (deep : Decl .impure → Code .impure → List (FVarId × Nat)) (name : Name)
    (values : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) : Prop :=
  ∀ d ∈ P, d.name = name → ∀ code, d.value = .code code →
    state.DeepParams (deep d code) d.params.toList values

/--
**The bodies of a module with checked drops refine from the calls of `deepSetsArguments` at lists
of locals and depths chosen for each body.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of whose
declarations has a generated callee emitted in the context of `resolved`, whose lowered function
`functions` maps its name to, with a body certified at `counted = true`, with no once read and no
self tail call, at the same `drops` (`callees`), that passes `ContractLine.checkCountedWith drops
excluded checked` (`lines`), a list `deep d code` of locals and depths of the body `code` of each
declaration `d` that has the locals that the checked drops release at depth `0` (`decs`), `let`s
that are `DeepFieldLet` at `deep d code` under every call relation within the closed calls of `P`
(`deepLets`), and the values of the arguments of each call of the body in a state with
`State.DeepBig (deep d code)` that are `deepSetsArguments P deep` (`callsSets`), primitives that
keep the big numbers and the heap fields (`primitivesKeep`, `fieldsKeep`), a module without `del`
and `oset` (`free`) and a ghost with the frame law: the bodies of `P` refine under
`WithCounts 0 (MpzTied ghost.headed entry)` from the calls of `deepSetsArguments P deep`, from the
arguments of their parameters that are not void (`BodiesRefineOnEntries`). Each body is
`MpzGhost.Framed.deepFieldsCallRun` at `deep d code`. It holds for every program.
-/
theorem MpzGhost.Framed.deepSetsBodiesRefineOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true [] [] false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    {deep : Decl .impure → Code .impure → List (FVarId × Nat)}
    (decs :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ ⦃objectId : FVarId⦄, objectId ∈ countedDecIds code → (objectId, 0) ∈ deep d code)
    (callsSets :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code, ∀ name arguments,
          declaration.value = .fap name arguments →
            ∀ ⦃calls : CertiLean.Runtime.Primitives⦄ ⦃source : CertiLean.Runtime.State⦄
              ⦃values : List CertiLean.Runtime.Value⦄,
              source.DeepBig (deep d code) →
                EvalArgs (CertiLean.Runtime.model calls) source arguments.toList values →
                  deepSetsArguments P deep name values source)
    (deepLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.DeepFieldLet { primitives with call := R } (deep d code)
              declaration)
    (primitivesKeep : primitives.KeepsBig) (fieldsKeep : primitives.KeepsBigFields)
    (free :
      ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body ∧ CertiLean.SetFree body) :
    BodiesRefineOnEntries (deepSetsArguments P deep)
      (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds P primitives
      functions := by
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed pre bound execution
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  exact framed.deepFieldsCallRun checkedProgramInput baseContext_eq bodyReady
    (lines _ member _ callee.value) primitivesKeep fieldsKeep free (decs _ member _ callee.value)
    closed (deepLets R closed _ member _ callee.value) refined entries
    (fun _ found _ _ value_eq _ _ holds evaluated =>
      callsSets _ member _ callee.value _ found _ _ value_eq holds.2 evaluated)
    typed bound (pre _ member rfl _ callee.value) execution

end CertiLean.CompCert.V318.Concrete.Runtime
