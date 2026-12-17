/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.WarmShapedTails
import CertiLean.Runtime.Contract.Knot
import CertiLean.Source.Closed.Transfer

/-!
# The members of a module with self tail calls that call no other member

`GeneratedCallee.bodyRefinesShapedAtWarm_of_calls` (`Runtime/Contract/WarmShaped.lean`) gives the
warm claim of the body of a member of a module that makes no self tail call. A member whose body
calls itself and names outside the module only, and partially applies no name, runs in the closed
calls of the module as in the closed calls of itself alone, where
`SelfTailCallee.warmShapedOnCallRefinesAt` (`Runtime/Contract/WarmShapedTails.lean`) gives its
claim with its self tail calls:

* `SelfTailCallee.memberRefinesShapedAtWarm`: the run of such a member under every call relation
  within the closed calls of the module refines at `ClightCallRunAtWarm (WithCounts 0 good) warm`
  from the non-void entries of its arguments, from a certificate of the member alone at a table of
  functions that maps no name of the member;
* `closedCallRunShapedTailsAtWarm_of_ready`: the members of a module, each certified in the module
  without self tail calls or alone with them, run from warm caller worlds with the calls of the
  module closed;
* `closedCallRunShapedAtWarm_of_ready`: the same at a module whose members make no self tail call.

They hold for every program, every module, every pair of tables and every such `warm`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
open CertiLean.Source.Ownership.Invariant (LetsHold)

section OnceShapedTails

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}

/--
**A member of a module with self tail calls that calls no other member refines from warm caller
worlds.** Let `f` be a self tail callee whose declaration is a member of `P`, named by no other
member (`unique`), whose body calls only its own name and names of no member of `P` and partially
applies no name (`calls`, `Source.LetCallsIn`), and is certified alone by
`CountedShapedReadyAt … [f.callee.declaration] … pointers cells claims … true` at a table
`functions'` that maps no name of the declaration (`unmapped`) and maps every other name as
`functions` does (`agrees`). When the primitives call no member of `P` (`outside`), their typed
calls refine at `functions` (`primitiveRuns`) and keep the shapes (`primitiveCalls`), the module of
the declaration alone passes the shape check (`module`), `good` survives a self tail call
(`jumps`), the names of the statics and cells are not the declaration's (`staticNames`,
`cellNames`), and every closed call of `P` at those names keeps the state and returns the stored
value (`staticReads`, `onceReads`): at every call relation `R` within the closed calls of `P`,
every terminating run of the body under `R` from shaped typed arguments refines at
`ClightCallRunAtWarm (WithCounts 0 good) warm` from the non-void entries of the arguments, at every
`warm` at which the statics are placed (`placed`) and the cells are warm (`cellsWarm`).

The run under `R` is a run in the closed calls of the declaration alone (`Source.exec_transfer`
and `Source.closedCall_transfer` at the names of the declaration and of no member), whose calls
refine at `functions'`: a closed call of the declaration alone is a primitive call or a call of
the declaration's name, which `functions'` does not map (`Source.closedCall_cases`). The claim is
`SelfTailCallee.warmShapedOnCallRefinesAt` at the caller worlds that `warm` gives. It holds for
every program, every module, every pair of tables and every such `warm`.
-/
theorem SelfTailCallee.memberRefinesShapedAtWarm (f : SelfTailCallee program runtime)
    {P : List (Decl .impure)} (member : f.callee.declaration ∈ P)
    (unique : ∀ d ∈ P, d.name = f.callee.declaration.name → d = f.callee.declaration)
    (calls :
      LetsHold
        (Source.LetCallsIn
          (fun name => name = f.callee.declaration.name ∨ ∀ d ∈ P, d.name ≠ name)
          fun _ => False)
        f.callee.code)
    {claims : ObjectShape → Prop}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : f.callee.baseContext = resolved.context runtimeBoundary)
    {signature : ShapeSignature}
    (literal :
      CertiLean.Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing :
      CertiLean.Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls :
      CallsShaped P signature (primitives.withPartialApply (GlobalInfo.ofDecls P)).call)
    (module : ModuleShaped [f.callee.declaration] signature)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good) (jumps : KeepsJump good)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions primitives.call)
    {functions' : Name → Option Clight.Function}
    (unmapped : functions' f.callee.declaration.name = none)
    (agrees : ∀ name function, functions' name = some function → functions name = some function)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {value : Name → SourceValue}
    (placed :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt f.callee.directContext program.input reserved
          allocation memory)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (staticNames : ∀ entry ∈ pointers, entry.1 ≠ f.callee.declaration.name)
    (cellNames : ∀ entry ∈ cells, entry.1 ≠ f.callee.declaration.name)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {excluded : List Name} {checked : List (Decl .impure)}
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds [f.callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])) functions'
        f.callee pointers cells claims (signature.locals f.callee.declaration.name) true
        (fun leaf => ContractLine.checkCounted excluded checked leaf = true) f.callee.code)
    {R : Source.CallRel
      (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped f.callee.declaration.params.toList arguments →
      ParametersShaped (signature.locals f.callee.declaration.name) state.heap
        f.callee.declaration.params.toList arguments →
      state.HeapBelowNext →
      bindParams (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec
          (Source.withCall
            (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) R)
          .empty entryState f.callee.code (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds
        f.callee.lowered.function (GeneratedValueType · f.callee.declaration.type)
        (nonvoidEntries f.callee.declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result := by
  intro arguments state entryState result bodyState typed shaped below bound execution
  have declarations :
      ∀ d ∈ P, (d.name = f.callee.declaration.name ∨ ∀ d' ∈ P, d'.name ≠ d.name) →
        d ∈ [f.callee.declaration] := by
    rintro d inP (named | other)
    · exact List.mem_singleton.mpr (unique d inP named)
    · exact absurd rfl (other d inP)
  have bodies :
      ∀ d ∈ [f.callee.declaration],
        (d.name = f.callee.declaration.name ∨ ∀ d' ∈ P, d'.name ≠ d.name) → ∀ body,
          d.value = .code body →
            LetsHold
              (Source.LetCallsIn
                (fun name => name = f.callee.declaration.name ∨ ∀ d ∈ P, d.name ≠ name)
                fun _ => False) body := by
    intro d single _ body isCode
    cases List.mem_singleton.mp single
    cases isCode.symm.trans f.callee.value
    exact calls
  have moved :=
    Source.exec_transfer
      (rt := Source.withCall
        (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))) R)
      (pa := CertiLean.Runtime.closurePartialApply (GlobalInfo.ofDecls [f.callee.declaration]))
      (fun _ never => never.elim) execution (fun _ _ found => by simp [JoinEnv.empty] at found)
      calls
  have alone :=
    Source.exec_mono
      (c := (primitives.closeCalls [f.callee.declaration]).call)
      (fun _ _ _ _ _ call => by
        exact Source.closedCall_transfer
          (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (S := fun name => name = f.callee.declaration.name ∨ ∀ d ∈ P, d.name ≠ name)
          (T := fun _ => False)
          (pa := CertiLean.Runtime.closurePartialApply
            (GlobalInfo.ofDecls [f.callee.declaration]))
          declarations bodies (fun _ never => never.elim) call.2 (closed _ _ _ _ _ call.1))
      moved
  have bound' :
      bindParams (CertiLean.Runtime.model (primitives.closeCalls [f.callee.declaration]))
          f.callee.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        (primitives.withPartialApply (GlobalInfo.ofDecls [f.callee.declaration])))
      (primitives.closeCalls [f.callee.declaration]).call _ _ _).trans
      ((Source.bindParams_withEffects
        (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        { (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))).effects
            with
          partialApply :=
            CertiLean.Runtime.closurePartialApply
              (GlobalInfo.ofDecls [f.callee.declaration]) } _ _ _).trans bound)
  have ran :=
    f.warmShapedOnCallRefinesAt (certified := certified) (primitives := primitives)
      (functions := functions') (statics := StaticValues.mk pointers value) (value := value)
      checkedProgramInput baseContext_eq (signature := signature) literal ⟨boxing.box, boxing.unbox⟩
      (fun name arguments state state' result call _ below =>
        primitiveCalls name arguments state state' result call
          (fun d inP named => absurd named (outside _ _ _ _ _ call d inP)) below)
      (fun _ _ _ _ call =>
        outside _ _ _ _ _ call _ member rfl)
      module keeps keepsIncrement keepsStore keepsPreserve keepsLet jumps
      (fun R' closed' name arguments state finalState result typedCall function mapped => by
        rcases Source.closedCall_cases (closed' _ _ _ _ _ typedCall.2) with
          primitive | ⟨d, single, rfl, _⟩
        · have other := outside _ _ _ _ _ primitive
          obtain ⟨reads, run⟩ :=
            primitiveRuns name arguments state finalState result
              (And.intro (fun d inP named => absurd named (other d inP)) primitive) function
              (agrees _ _ mapped)
          refine ⟨reads, ClightCallRunAt.mono ?_ run⟩
          rintro - ⟨d, single, named⟩
          cases List.mem_singleton.mp single
          exact absurd named (other _ member)
        · cases List.mem_singleton.mp single
          rw [unmapped] at mapped
          cases mapped)
      unmapped tagRuns
      (fun entry inPointers =>
        ⟨staticNames entry inPointers, fun call =>
          staticReads entry inPointers (Source.closedCall_prim call)⟩)
      valueTyped
      (fun entry inCells =>
        ⟨cellNames entry inCells, fun call =>
          onceReads entry inCells (Source.closedCall_prim call)⟩)
      ready arguments state entryState bodyState result typed shaped below bound' alone
  exact fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid warmed related casted =>
    ran reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid ⟨placed warmed, cellsWarm warmed⟩ related casted

/--
**The counted shaped members of a module with ground and once reads, some of them with self tail
calls, run from warm caller worlds with the calls of the module closed.** Let every declaration `d`
of `P` have a generated callee whose function `functions` maps `d` to and whose ground statics
`pointers` are placed at every warm caller world, and whose body is either certified in the module
by `CountedShapedReadyAt … P … false` (no self tail call), or calls only its own name and names of
no member of `P`, partially applies no name, and is certified alone by
`CountedShapedReadyAt … [d] … true` at a table that maps no name of `d` and every other name as
`functions` does, with the premises of `SelfTailCallee.memberRefinesShapedAtWarm` on `d`. Under
the premises on `good`, `warm`, the shapes, the reads of both tables and the primitive calls of
`closedCallRunShapedAtWarm_of_ready`: every terminating run of the body `code` of a declaration
`d` of `P` in the model of `primitives.closeCalls P`, entered with arguments of the parameter types
and shapes of `d` bound in the frame `Source.Model.enter state` of a state below its heap frontier,
is a `ClightCallRunAtWarm (WithCounts 0 good) warm` of the function that `functions` maps the name
of `d` to, from `state` to `Source.Model.leave state bodyState`.

The run under the closed calls is a run under their calls on shaped arguments
(`HeapInvariant.exec_shapedCalls`). Those calls refine by the call knot on shaped arguments
(`callsRefineShapedWith_closeCalls`) at the run from the arguments that the C functions take
(`EntriesRun`): the primitive calls refine from every warm caller world and, being at no name of
`P`, at the entries (`CallsRefineWith.entries`); the bodies refine on shaped arguments
(`BodiesRefineShapedWith.of_module`) at every call relation within the closed calls, by
`GeneratedCallee.bodyRefinesShapedAtWarm_of_calls` for a member without self tail calls, under the
calls with the `Array` calls (`closedCall_withArrayCalls`) where no call of the table runs
(`TableCallsRefineAt.of_closedCall`), and by `SelfTailCallee.memberRefinesShapedAtWarm` for a
member with them. The body of `d` is then that run under the shaped closed calls, from the non-void
entries of the arguments, which is the run from all of them (`ClightCallRunAtWarm.allArguments`).
It holds for every program, every module, every pair of tables and every such `warm`.
-/
theorem closedCallRunShapedTailsAtWarm_of_ready
    (checkedProgramInput : program.input = certified.program) {P : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    {claims : ObjectShape → Prop} {signature : ShapeSignature}
    {excluded : List Name} {checked : List (Decl .impure)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (members :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          (CountedShapedReadyAt certified program runtime projectionIds P
              (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee pointers cells
              claims (signature.locals d.name) false
              (fun leaf => ContractLine.checkCounted excluded checked leaf = true) callee.code ∨
            (d.params.toList.map fun parameter => parameter.fvarId.name).Nodup ∧
              d.name ∉ Source.primNames ∧ (∀ d' ∈ P, d'.name = d.name → d' = d) ∧
              LetsHold
                (Source.LetCallsIn (fun name => name = d.name ∨ ∀ d' ∈ P, d'.name ≠ name)
                  fun _ => False)
                callee.code ∧
              ModuleShaped [d] signature ∧ KeepsJump good ∧
              (∀ entry ∈ pointers, entry.1 ≠ d.name) ∧ (∀ entry ∈ cells, entry.1 ≠ d.name) ∧
              ∃ functions' : Name → Option Clight.Function, functions' d.name = none ∧
                (∀ name function, functions' name = some function →
                  functions name = some function) ∧
                CountedShapedReadyAt certified program runtime projectionIds [d]
                  (primitives.withPartialApply (GlobalInfo.ofDecls [d])) functions' callee
                  pointers cells claims (signature.locals d.name) true
                  (fun leaf => ContractLine.checkCounted excluded checked leaf = true)
                  callee.code))
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    (literal :
      CertiLean.Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing :
      CertiLean.Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls :
      CallsShaped P signature (primitives.withPartialApply (GlobalInfo.ofDecls P)).call)
    (module : ModuleShaped P signature)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (isCode : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
      state.HeapBelowNext →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
        (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
        result := by
  intro arguments state entryState result bodyState typed shaped below bound execution
  have lengths :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length := fun d member _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _, _⟩ := members d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  have bodies :
      ∀ {R : Source.CallRel
          (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))},
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        CallsRefineWith
          (fun name => EntriesRun
            (ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds) P name)
          P functions R →
        ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
          ∀ arguments state entryState result bodyState,
            ParametersTyped d.params.toList arguments →
            ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
            state.HeapBelowNext →
            bindParams
                (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
                d.params.toList arguments (Source.Model.enter state) = some entryState →
            Exec
                (Source.withCall
                  (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
                  R)
                .empty entryState body (.returned result bodyState) →
            ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
              (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
              (Source.Model.leave state bodyState) result := by
    intro R closed refined d member body isCode function mapped
    obtain ⟨callee, rfl, baseContext_eq, functionLookup, placed, ready⟩ := members d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    cases isCode.symm.trans callee.value
    rcases ready with ready | ⟨nodup, notPrimitive, unique, calls, alone, jumps, staticNames,
      cellNames, functions', unmapped, agrees, readyAlone⟩
    · exact callee.bodyRefinesShapedAtWarm_of_calls checkedProgramInput baseContext_eq value
        lengths placed ready keeps keepsIncrement keepsStore keepsPreserve keepsLet transport mono
        valueTyped cellsWarm tagRuns
        (fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
        (fun _ _ => TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
        (fun entry member _ _ _ _ call => staticReads entry member (closed _ _ _ _ _ call))
        (fun entry member _ _ _ _ call => onceReads entry member (closed _ _ _ _ _ call))
        refined
    · exact SelfTailCallee.memberRefinesShapedAtWarm ⟨callee, nodup, notPrimitive⟩ member unique
        calls checkedProgramInput baseContext_eq literal boxing primitiveCalls alone outside keeps
        keepsIncrement keepsStore keepsPreserve keepsLet jumps primitiveRuns unmapped agrees
        tagRuns placed cellsWarm valueTyped staticNames cellNames staticReads onceReads readyAlone
        closed
  have refined :=
    callsRefineShapedWith_closeCalls
      (run := fun name => EntriesRun
        (ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds) P name)
      (fun _ _ _ _ _ _ _ _ weaken entries =>
        EntriesRun.imp entries fun _ run reserved allocation memory argumentValues caller
            callerLocals callerTemps continuation temporary relation holds reservedValid warmed
            related casted =>
          let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
              finalGood, valueRelated, resultTyped⟩ :=
            run reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary relation holds reservedValid warmed related casted
          ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
            finalGood, valueRelated, weaken resultTyped⟩)
      (CallsRefineWith.shaped
        (CallsRefineWith.entries
          (run := ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds)
          outside
          (CallsRefineWith.imp
            (run := fun _ function resultTyped arguments =>
              ClightCallRunAt (WithCounts 0 good) program runtime projectionIds function
                resultTyped arguments)
            primitiveRuns fun _ _ _ _ _ _ _ run reserved allocation memory argumentValues caller
                callerLocals callerTemps continuation temporary relation holds reservedValid _
                related casted =>
              run reserved allocation memory argumentValues caller callerLocals callerTemps
                continuation temporary relation holds reservedValid related casted)))
      (BodiesRefineShapedWith.of_module literal boxing primitiveCalls module
        fun R closed refined d member body value function mapped arguments state entryState
            result bodyState typed shaped below bound execution =>
          .inl ⟨d, member, rfl, bodies closed refined d member body value function mapped
            arguments state entryState result bodyState typed shaped below bound execution⟩)
  have restricted :=
    HeapInvariant.exec_shapedCalls (primitives := primitives.closeCalls P) literal
      ⟨boxing.box, boxing.unbox⟩ (closedCall_callsShaped literal boxing primitiveCalls module)
      execution (module d member code isCode) (HeapInvariant.bindParams_enter shaped below bound)
  have length := lengths d member function mapped
  exact ClightCallRunAtWarm.allArguments (bindParams_length_eq_of_some bound) length
    (bodies (R := shapedCalls P signature (primitives.closeCalls P).call)
      (fun _ _ _ _ _ call => call.1) refined d member code isCode function mapped arguments state
      entryState result bodyState typed shaped below
      ((Source.bindParams_withCall
          (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
          (primitives.closeCalls P).call _ _ _).symm.trans bound)
      restricted)

/--
**The counted shaped members of a module with ground and once reads run from warm caller worlds
with the calls of the module closed.** `closedCallRunShapedTailsAtWarm_of_ready` at a module whose
members make no self tail call: let every declaration `d` of `P` have a generated callee whose
function `functions` maps `d` to, whose ground statics `pointers` are placed at every warm caller
world, and whose body is certified by `CountedShapedReadyAt … P … false` (`callees`). Then every
terminating run of the body `code` of a declaration `d` of `P` in the model of
`primitives.closeCalls P`, entered with arguments of the parameter types and shapes of `d` bound
in the frame `Source.Model.enter state` of a state below its heap frontier, is a
`ClightCallRunAtWarm (WithCounts 0 good) warm` of the function that `functions` maps the name of
`d` to, from `state` to `Source.Model.leave state bodyState`. It holds for every program, every
module, every pair of tables and every such `warm`.
-/
theorem closedCallRunShapedAtWarm_of_ready
    (checkedProgramInput : program.input = certified.program) {P : List (Decl .impure)}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    {claims : ObjectShape → Prop} {signature : ShapeSignature}
    {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime,
        callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CountedShapedReadyAt certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee pointers cells
            claims (signature.locals d.name) false
            (fun leaf => ContractLine.checkCounted excluded checked leaf = true) callee.code)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsIncrement : KeepsIncrementZero good)
    (keepsStore : KeepsReplaceStore good) (keepsPreserve : KeepsPreserveTarget good)
    (keepsLet : KeepsLetAssign good)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (tagRuns :
      ∀ {shapes : ShapeContext} {ids : GeneratedMain.InlineHeaderClight.Identifiers}
        {base : Runtime.Interface} {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns program base ids projectionIds (HeapInvariant shapes)
              [WithCounts 0 good] discriminant)
    (literal :
      CertiLean.Runtime.LiteralRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P))
        RuntimeLimits.lean64)
    (boxing :
      CertiLean.Runtime.BoxingRefinement (primitives.withPartialApply (GlobalInfo.ofDecls P)))
    (primitiveCalls :
      CallsShaped P signature (primitives.withPartialApply (GlobalInfo.ofDecls P)).call)
    (module : ModuleShaped P signature)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P functions primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (isCode : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      ParametersShaped (signature.locals d.name) state.heap d.params.toList arguments →
      state.HeapBelowNext →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds function
        (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
        result :=
  closedCallRunShapedTailsAtWarm_of_ready checkedProgramInput value
    (fun d member =>
      let ⟨callee, named, baseContext_eq, functionLookup, placed, ready⟩ := callees d member
      ⟨callee, named, baseContext_eq, functionLookup, placed, .inl ready⟩)
    keeps keepsIncrement keepsStore keepsPreserve keepsLet transport mono valueTyped cellsWarm
    tagRuns literal boxing primitiveCalls module staticReads onceReads outside primitiveRuns member
    isCode mapped

end OnceShapedTails

end CertiLean.CompCert.V318.Concrete.Runtime
