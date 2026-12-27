/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.DropsModule
public import CertiLean.Contract.Owned.BigCheck

/-!
# Runs of owned locals beside big numbers that call a module with checked drops

The claim `OwnedBigCallRefinesAtPrims` of a declaration outside a module `P` with checked drops
takes its calls of `P` from a refinement of the closed calls of `P` from their precondition
`countedBigArguments P` (`OwnedBigReady.callReturnCalls_of_refinesOn`):

* `Closing.Input.moduleCallsRefineOn_of`: at an entry world and an entry heap, from the premises
  of the knot `Closing.Input.countedDropsModuleCallRefinesAt_of` there, with any precondition
  `pre` in place of `countedBigArguments P`, the typed calls of the closed calls of `P` refine from
  the calls of `pre` (`CallsRefineOn`) under the counts and the tie of the headed ghost of that
  world and heap.
* `Closing.Input.countedDropsOwnedBigCallRefinesAt_of`: the claim `OwnedBigCallRefinesAtPrims`
  of a declaration whose body is `OwnedBigReady` at every entry world and entry heap from that
  refinement, at every precondition (`ownedBigCallRefinesAtPrims_of`).
* `Closing.Input.countedDropsOwnedBigCallRefinesAt_of_check`: the same claim of a declaration
  whose body `checkOwnedBig` accepts at sound tests (`checkOwnedBig_sound`).
* `MpzGhost.Framed.ownedBigCallRun`: the call of a member whose body releases owned locals
  beside big numbers and ends with returns of locals or of calls of the module
  (`OwnedBigReadyWith` at `OwnedBigReady.ReturnRun`), entered from `ownedBigArguments`, under the
  counts and the tie of the headed ghost (`ClightCallRunAt`).
* `MpzGhost.Framed.ownedBigDropsBodiesRefineOn`: the bodies of a module whose members are such
  members or have checked drops refine under the counts and the tie from the calls of a
  precondition that gives `ownedBigArguments` at the first and big numbers at the dropped locals
  of the others (`BodiesRefineOnEntries`).

All hold for every program and every source primitives.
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

namespace Input

variable {input : Input}

/-- **The closed calls of a module refine from a precondition.** At an entry world `entry` and an
entry heap `entryHeap`: if every declaration of `P` has a generated callee whose function
`functions` gives its name (`callees`), the bodies of `P` refine at `primitives` with the partial
applications of `P` from the calls of `pre` (`refined`) and the primitive calls of `primitives` do
too (`primitiveEntries`), then the typed calls of the closed calls of `P`
(`primitives.closeCalls P`) refine from the calls of `pre` (`CallsRefineOn`) under the counts and
the tie of the headed ghost `(ghostOf entry entryHeap).headed`: the knot
`callsRefineEntriesOn_closeCalls`, with one C parameter per non-void parameter of each declaration
of `P` (`JoinedCallee.parameters_length`), and `CallsRefineOn.ofEntries`. -/
theorem moduleCallsRefineOn_of {primitives : CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (callees :
      ∀ d ∈ P,
        ∃ callee : GeneratedCallee input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed),
          callee.declaration = d ∧ functions d.name = some callee.lowered.function)
    (refined :
      BodiesRefineOnEntries pre
        (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
        (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
          (ghostOf entry entryHeap).headed)
        projectionIds P (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveEntries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun
              (ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed) projectionIds)
              P name function resultTyped arguments state finalState result)
        P functions primitives.call) :
    CallsRefineOn pre
      (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed)
      projectionIds P functions (primitives.closeCalls P).call := by
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d member _ mapped => by
    obtain ⟨callee, rfl, functionLookup⟩ := callees d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  exact CallsRefineOn.ofEntries length
    (callsRefineEntriesOn_closeCalls primitiveEntries length refined)

/-- **The claim of a declaration outside a module with checked drops whose body releases owned
locals beside big numbers.** For an input `input`, a ghost `ghostOf entry entryHeap` with the frame
law at every entry world and entry heap (`framed`) and the premises of `moduleCallsRefineOn_of` at
a precondition `pre` at every entry world and entry heap (`callees`, `refined`,
`primitiveEntries`): if at every entry world and entry heap, from the refinement of the closed
calls of `P` from the calls of `pre` (`CallsRefineOn`), a generated callee of `declaration` with
the function `function` and the code `code` has a body that is `OwnedBigReady` at the tie of the
headed ghost from the owned parameters outside `bigs` (`route`), then the declaration has the
claim `OwnedBigCallRefinesAtPrims`: `ownedBigCallRefinesAtPrims_of` at the calls of
`moduleCallsRefineOn_of`. It holds for every program and precondition. -/
theorem countedDropsOwnedBigCallRefinesAt_of {primitives : CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ functions d.name = some callee.lowered.function)
    (refined :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        BodiesRefineOnEntries (pre)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveEntries :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            pre name arguments state →
              EntriesRun
                (ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                  input.program
                  (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                    (ghostOf entry entryHeap).headed) projectionIds)
                P name function resultTyped arguments state finalState result)
          P functions primitives.call)
    {declaration : Decl .impure} {code : Code .impure} {function : Clight.Function}
    {bigs : List FVarId}
    (route :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (pre)
            (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P functions (primitives.closeCalls P).call →
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            callee.lowered.function = function ∧ callee.code = code ∧
            OwnedBigReady input.programCertificate input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed)
              projectionIds (primitives.closeCalls P) callee.directContext declaration.type
              function 0 P functions (MpzTied (ghostOf entry entryHeap).headed entry) bigs 0
              ((CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
                (declaration.params.toList.map (·.fvarId))).filter
                  fun fvarId => !bigs.contains fvarId)
              [] code) :
    OwnedBigCallRefinesAtPrims primitives base ghostOf input.program projectionIds P function
      declaration bigs code :=
  ownedBigCallRefinesAtPrims_of (certified := input.programCertificate) framed rfl
    fun entry entryHeap =>
      route entry entryHeap
        (moduleCallsRefineOn_of entry entryHeap (callees entry entryHeap)
          (refined entry entryHeap) (primitiveEntries entry entryHeap))

/-- **The claim of a declaration outside a module with checked drops, from the test of its
body.** `countedDropsOwnedBigCallRefinesAt_of` at the route of `checkOwnedBig_sound`: if at every
entry world and entry heap, from the refinement of the closed calls of `P` from the calls of
`countedBigArguments P`, a generated callee of `declaration` with the function `function` and the
code `code` has, in its direct context at the headroom `0` and the tie of the headed ghost, a
sound `run` and a sound `moduleCall` (`OwnedBigReady`), calls of `primitives` that refine under
the counts, the fact and the tie, a `ContractLet` at every `let` that `contract` accepts whose
closed calls are calls of `primitives`, the literal premises and the decrement premises, and
`checkOwnedBig` accepts `code` from the owned parameters outside `bigs` and no borrowed local
(`route`), then the declaration has the claim `OwnedBigCallRefinesAtPrims`. The tie of the headed
ghost gives the premise `ties`. -/
theorem countedDropsOwnedBigCallRefinesAt_of_check {primitives : CertiLean.Runtime.Primitives}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ P,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ functions d.name = some callee.lowered.function)
    (refined :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        BodiesRefineOnEntries (countedBigArguments P)
          (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds P (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions)
    (primitiveEntries :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            countedBigArguments P name arguments state →
              EntriesRun
                (ClightCallRunAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                  input.program
                  (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                    (ghostOf entry entryHeap).headed) projectionIds)
                P name function resultTyped arguments state finalState result)
          P functions primitives.call)
    {declaration : Decl .impure} {code : Code .impure} {function : Clight.Function}
    {bigs : List FVarId} {contract : LetDecl .impure → Code .impure → Bool}
    {moduleCall : LetDecl .impure → Bool} {run : List FVarId → List FVarId → Code .impure → Bool}
    {fuel : Nat}
    (route :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineOn (countedBigArguments P)
            (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) input.program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed)
            projectionIds P functions (primitives.closeCalls P).call →
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = declaration ∧
            callee.baseContext = input.resolved.context input.runtime ∧
            callee.lowered.function = function ∧ callee.code = code ∧
            (∀ owned borrowed code, run owned borrowed code = true →
              OwnedBigReady input.programCertificate input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed)
                projectionIds (primitives.closeCalls P) callee.directContext declaration.type
                function 0 P functions (MpzTied (ghostOf entry entryHeap).headed entry) bigs 0
                owned borrowed code) ∧
            (∀ owned borrowed localDeclaration, moduleCall localDeclaration = true →
              OwnedBigReady input.programCertificate input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed)
                projectionIds (primitives.closeCalls P) callee.directContext declaration.type
                function 0 P functions (MpzTied (ghostOf entry entryHeap).headed entry) bigs 0
                owned borrowed (.let localDeclaration (.return localDeclaration.fvarId))) ∧
            (∀ owned borrowed,
              CallsRefineAt (WithCounts 0 fun allocation state memory =>
                  (CertiLean.Runtime.OwnedLocalsReady owned borrowed state ∧
                      state.DropsBig bigs) ∧
                    MpzTied (ghostOf entry entryHeap).headed entry allocation state memory)
                input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed)
                projectionIds P functions primitives.call) ∧
            (∀ localDeclaration next, contract localDeclaration next = true →
              ∃ call : ContractLet input.program callee.directContext function functions P
                  (primitives.closeCalls P) localDeclaration next,
                ∀ arguments state finalState result,
                  (primitives.closeCalls P).call call.target.name arguments state finalState
                      result →
                    primitives.call call.target.name arguments state finalState result) ∧
            ((∃ functionDeclaration : Decl .impure, callee.directContext = {
                input.resolved.context input.runtime with
                currentFunction := functionDeclaration.name
                currentParameters := functionDeclaration.params }) ∧
              CertiLean.Runtime.LiteralRefinement (primitives.closeCalls P)
                RuntimeLimits.lean64 ∧
              Nonempty
                (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
                  input.header)) ∧
            (RefCountRuntimeLayer.Includes
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed) ∧
              CertiLean.Runtime.DecrementRefinement (primitives.closeCalls P) ∧
              Nonempty
                (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate
                  LP64ClightContext.context input.header)) ∧
            checkOwnedBig callee.directContext contract moduleCall run bigs fuel
                ((CertiLean.Runtime.ownedArguments (declaration.params.toList.map (·.borrow))
                  (declaration.params.toList.map (·.fvarId))).filter
                    fun fvarId => !bigs.contains fvarId)
                [] code = true) :
    OwnedBigCallRefinesAtPrims primitives base ghostOf input.program projectionIds P function
      declaration bigs code :=
  countedDropsOwnedBigCallRefinesAt_of framed callees refined primitiveEntries
    fun entry entryHeap refinement => by
      obtain ⟨callee, declaration_eq, baseContext_eq, function_eq, code_eq, runSound,
          moduleCallSound, calls, contractLet, literals, decrements, checked⟩ :=
        route entry entryHeap refinement
      exact ⟨callee, declaration_eq, baseContext_eq, function_eq, code_eq,
        checkOwnedBig_sound runSound moduleCallSound calls contractLet literals decrements
          ⟨ghostOf entry entryHeap, fun tied => tied.2⟩ checked⟩

end Input

end Closing

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/--
**The call of a member whose body releases owned locals beside big numbers.**

For a checked program assembled from `certified` (`checkedProgramInput`), a ghost with the frame
law, a generated callee emitted in the context of `resolved` whose parameters have distinct names
(`distinct`) and whose body is `OwnedBigReadyWith` at the primitives with the calls of a call
relation `R`, the headroom `0`, the tie `MpzTied ghost.headed entry` and the run class of the
returns (`OwnedBigReady.ReturnRun`), from the owned parameters outside `bigs` and no borrowed local
(`ready`): every terminating run of the body under `R`, entered with typed arguments that are
`State.BigParams` at `bigs` (`big`) and whose values at the owned parameters outside `bigs` are
`ArgumentsReady` (`argumentsReady`) in the caller state, is a `ClightCallRunAt` under
`WithCounts 0 (MpzTied ghost.headed entry)` from the arguments of the parameters that are not void
(`nonvoidEntries`).

It is `ClightCallRunAt.of_locatedRecursiveOn_warm` at the simulation
`OwnedBigReady.countedReturnRecursiveAt_return` with `extra := MpzTied ghost.headed entry` (kept
by `MpzGhost.Framed.keepsPreserveTarget`, `MpzGhost.Framed.keeps`,
`MpzGhost.Framed.keepsDecrement` and `MpzGhost.Framed.keepsRelease`), entered at the counts
(`CountsReady.of_bindParams`), the owned locals and the big numbers of `ownedBigEntry` and the tie
(`TieKeeps.preserve`; the binding keeps the heap). It holds for every program.
-/
theorem MpzGhost.Framed.ownedBigCallRun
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
    {R : Source.CallRel (CertiLean.Runtime.model primitives)} {bigs : List FVarId}
    (ready :
      OwnedBigReadyWith certified program runtime projectionIds { primitives with call := R }
        callee.directContext callee.declaration.type callee.lowered.function 0 P functions
        (MpzTied ghost.headed entry) bigs
        (OwnedBigReady.ReturnRun callee.directContext callee.declaration.type 0) 0
        ((CertiLean.Runtime.ownedArguments (callee.declaration.params.toList.map (·.borrow))
          (callee.declaration.params.toList.map (·.fvarId))).filter
            fun fvarId => !bigs.contains fvarId)
        [] callee.code)
    (distinct : (callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (big : state.BigParams bigs callee.declaration.params.toList arguments)
    (argumentsReady :
      CertiLean.Runtime.ArgumentsReady
        (CertiLean.Runtime.ownedArguments
          (callee.declaration.params.toList.map fun param =>
            param.borrow || bigs.contains param.fvarId)
          arguments)
        state)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAt (WithCounts 0 (MpzTied ghost.headed entry)) program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have boundCall :=
    (Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans bound
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have entryFact := ownedBigEntry distinct bound big argumentsReady
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have tieKeeps := framed.headed.keeps projectionIds entry
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid related casted
  exact
    ClightCallRunAt.of_locatedRecursiveOn_warm callee (primitives := { primitives with call := R })
      (good := WithCounts 0 (MpzTied ghost.headed entry))
      (premise := WithCounts 0 (MpzTied ghost.headed entry))
      (warm := fun _ _ _ => True) (invariant := none)
      (pre := fun allocation sourceState memory =>
        CountsReady 0 allocation sourceState memory ∧
          (CertiLean.Runtime.OwnedLocalsReady
              ((CertiLean.Runtime.ownedArguments
                  (callee.declaration.params.toList.map (·.borrow))
                  (callee.declaration.params.toList.map (·.fvarId))).filter
                fun fvarId => !bigs.contains fvarId)
              [] sourceState ∧
            sourceState.DropsBig bigs) ∧
          MpzTied ghost.headed entry allocation sourceState memory)
      (fun _ _ _ _ _ _ _ _ _ => by
        intro valid avoids below unreserved _ _ _ _ _ located premises
        exact OwnedBigReady.countedReturnRecursiveAt_return (executionContinuation := .stop)
          (sourceJoins := JoinEnv.empty) (sourceResult := .returned result bodyState)
          checkedProgramInput callee.functionNames
          (programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl)
          (framed.headed.keepsPreserveTarget entry) tieKeeps (framed.headed.keepsDecrement entry)
          (framed.headed.keepsRelease entry) ready valid avoids below unreserved located
          premises.1 premises.2.1 premises.2.2)
      boundCall
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ relation both extension preserved =>
        ⟨both.1.of_bindParams relation bound extension preserved, entryFact,
          tieKeeps.heap (tieKeeps.preserve both.2 relation extension preserved) boundHeap⟩)
      execution (fun _ _ both => ⟨both.1, tieKeeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid trivial related casted

/--
**The bodies of a module whose members either release owned locals beside big numbers or have
checked drops refine from a precondition.**

For a checked program assembled from `certified` (`checkedProgramInput`), a ghost with the frame
law, a module `P` each of whose declarations has a generated callee emitted in the context of
`resolved` whose lowered function `functions` maps its name to (`callees`), without `del`
(`free`), primitives that keep the big numbers (`primitivesKeep`), a list `names` of the members
that release owned locals beside the big numbers of `bigsOf`, lists `ids code` of locals of the
other bodies and a precondition `pre`:

* each member named in `names` has parameters with distinct names (`distinct`), `pre` at its name
  gives `ownedBigArguments P bigsOf` (`ownedPre`), and it has a generated callee emitted in the
  context of `resolved` whose lowered function `functions` maps its name to and whose body, under
  every call relation `R` within the closed calls of `P` whose calls of `pre` refine
  (`CallsRefineOn`), is `OwnedBigReadyWith` at the primitives with the calls of `R`, the headroom
  `0`, the tie of the headed ghost and the run class of the returns, from the owned parameters
  outside `bigsOf` and no borrowed local (`owned`; every callee of `callees` has the same direct
  context, function and body);
* each other member has a body certified at `counted = true` with no once read and no self tail
  call at `drops` (in `callees`), that passes `ContractLine.checkCountedWith drops excluded
  checked` (`lines`), whose `let`s evaluate to big numbers at the destinations that it drops or
  that `ids code` names (`bigLets`, `BigLet`), whose calls satisfy `pre` in every state with
  `State.DropsBig` at those locals (`dropsCalls`, `CallArgumentsPre`), and `pre` at its name gives
  `State.BigParams` at those locals (`dropsBig`):

the bodies of `P` refine under `WithCounts 0 (MpzTied ghost.headed entry)` from the calls of `pre`
(`BodiesRefineOnEntries`). The members of `names` are `MpzGhost.Framed.ownedBigCallRun`, the
others `MpzGhost.Framed.countedDropsCallRun`. It holds for every program, module, list `names`
and precondition.
-/
theorem MpzGhost.Framed.ownedBigDropsBodiesRefineOn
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
    {names : List Name} {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        (d.name ∉ names →
          CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
            callee true [] [] false drops callee.code))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, d.name ∉ names → ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body)
    (primitivesKeep : primitives.KeepsBig)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, d.name ∉ names → ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet { primitives with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsCalls :
      ∀ d ∈ P, d.name ∉ names → ∀ code, d.value = .code code →
        CallArgumentsPre pre (countedDecIds code ++ ids code) code)
    (dropsBig :
      ∀ d ∈ P, d.name ∉ names → ∀ code, d.value = .code code →
        ∀ ⦃arguments : List CertiLean.Runtime.Value⦄ ⦃state : CertiLean.Runtime.State⦄,
          pre d.name arguments state →
            state.BigParams (countedDecIds code ++ ids code) d.params.toList arguments)
    {bigsOf : Name → List FVarId}
    (ownedPre :
      ∀ d ∈ P, d.name ∈ names →
        ∀ ⦃arguments : List CertiLean.Runtime.Value⦄ ⦃state : CertiLean.Runtime.State⦄,
          pre d.name arguments state → ownedBigArguments P bigsOf d.name arguments state)
    (distinct : ∀ d ∈ P, d.name ∈ names → (d.params.toList.map (·.fvarId.name)).Nodup)
    (owned :
      ∀ d ∈ P, d.name ∈ names →
        ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
          callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
            (∀ name arguments state finalState result, R name arguments state finalState result →
              Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave name arguments state finalState result) →
            CallsRefineOn pre (WithCounts 0 (MpzTied ghost.headed entry)) program runtime
              projectionIds P functions R →
              OwnedBigReadyWith certified program runtime projectionIds
                { primitives with call := R } callee.directContext d.type
                callee.lowered.function 0 P functions (MpzTied ghost.headed entry) (bigsOf d.name)
                (OwnedBigReady.ReturnRun callee.directContext d.type 0) 0
                ((CertiLean.Runtime.ownedArguments (d.params.toList.map (·.borrow))
                  (d.params.toList.map (·.fvarId))).filter
                    fun fvarId => !(bigsOf d.name).contains fvarId)
                [] callee.code) :
    BodiesRefineOnEntries pre (WithCounts 0 (MpzTied ghost.headed entry)) program runtime
      projectionIds P primitives functions := by
  intro R closed refined entries d member code value function mapped arguments state entryState
    result bodyState typed held bound execution
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  by_cases named : callee.declaration.name ∈ names
  · obtain ⟨big, argumentsReady⟩ :=
      ownedPre _ member named held callee.declaration member rfl callee.code callee.value
    obtain ⟨checkedCallee, declaration_eq, checkedBase, checkedLookup, checkedReady⟩ :=
      owned _ member named
    have function_eq : checkedCallee.lowered.function = callee.lowered.function :=
      Option.some.inj (checkedLookup.symm.trans functionLookup)
    have context_eq : checkedCallee.directContext = callee.directContext := by
      rw [checkedCallee.context_eq, callee.context_eq, checkedBase, baseContext_eq,
        declaration_eq]
    have code_eq : checkedCallee.code = callee.code := by
      have same := callee.value.symm.trans (declaration_eq ▸ checkedCallee.value)
      injection same with same
      exact same.symm
    have ready := checkedReady R closed refined
    rw [function_eq, context_eq, code_eq] at ready
    exact framed.ownedBigCallRun checkedProgramInput baseContext_eq ready
      (distinct _ member named) typed bound big argumentsReady execution
  · exact framed.countedDropsCallRun checkedProgramInput baseContext_eq (bodyReady named)
      (lines _ member named _ callee.value) primitivesKeep free closed
      (bigLets R closed _ member named _ callee.value) refined entries
      (dropsCalls _ member named _ callee.value) typed bound
      (dropsBig _ member named _ callee.value held) execution

end CertiLean.CompCert.V318.Concrete.Runtime
